#include <libproc.h>
#include <caml/mlvalues.h>

/* The memory top reports for a process, which counts what macOS has compressed
   or swapped out, or -1 once the process is gone. */
value fuzzycaml_footprint(value pid)
{
  struct rusage_info_v2 info;
  if (proc_pid_rusage(Int_val(pid), RUSAGE_INFO_V2, (rusage_info_t *)&info) != 0)
    return Val_long(-1);
  return Val_long(info.ri_phys_footprint);
}
