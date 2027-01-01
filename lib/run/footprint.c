#include <caml/mlvalues.h>
#include <sys/statvfs.h>

/* The megabytes that can still be written to the disk of [dir], or 0 if it has no room for
   more files. A disk without a fixed number of files reports 0 files in total. */
value fuzzycaml_free_mb(value dir)
{
  struct statvfs disk;
  if (statvfs(String_val(dir), &disk) != 0)
    return Val_long(Max_long);
  if (disk.f_files > 0 && disk.f_favail < 100)
    return Val_long(0);
  return Val_long((unsigned long long)disk.f_bavail * disk.f_frsize / 1048576);
}

#ifdef __APPLE__
#include <libproc.h>

/* The memory top reports for a process, which counts what macOS has compressed
   or swapped out, or -1 once the process is gone. */
value fuzzycaml_footprint(value pid)
{
  struct rusage_info_v2 info;
  if (proc_pid_rusage(Int_val(pid), RUSAGE_INFO_V2, (rusage_info_t *)&info) != 0)
    return Val_long(-1);
  return Val_long(info.ri_phys_footprint);
}
#else
#include <stdio.h>
#include <string.h>
#include <unistd.h>

/* A child shares the memory of the fuzzer until it has started its own program,
   and /proc then reports the fuzzer's memory for it. Its executable is still the
   fuzzer's at that point. */
static int not_started(int pid)
{
  char path[64], own[4096], other[4096];
  snprintf(path, sizeof path, "/proc/%d/exe", pid);
  ssize_t own_length = readlink("/proc/self/exe", own, sizeof own);
  ssize_t length = readlink(path, other, sizeof other);
  return length > 0 && length == own_length && memcmp(own, other, length) == 0;
}

/* The resident and swapped out memory of a process, or -1 once it is gone. A
   child that has not started its program yet counts as 0. */
value fuzzycaml_footprint(value pid)
{
  if (not_started(Int_val(pid)))
    return Val_long(0);
  char path[64], line[256];
  long kilobytes, total = -1;
  snprintf(path, sizeof path, "/proc/%d/status", Int_val(pid));
  FILE *status = fopen(path, "r");
  if (status == NULL)
    return Val_long(-1);
  while (fgets(line, sizeof line, status) != NULL)
    if (sscanf(line, "VmRSS: %ld", &kilobytes) == 1 || sscanf(line, "VmSwap: %ld", &kilobytes) == 1)
      total = (total < 0 ? 0 : total) + kilobytes;
  fclose(status);
  return Val_long(total < 0 ? -1 : total * 1024);
}
#endif
