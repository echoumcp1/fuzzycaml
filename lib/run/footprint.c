#include <caml/mlvalues.h>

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

/* The resident and swapped out memory of a process, or -1 once it is gone. */
value fuzzycaml_footprint(value pid)
{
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
