/* CBMC harness: bit-precise equivalence of c/ccp.c with the Lean specifications.

   The specifications guardToolCallSpec, routeAidSpec and routeAidDonorSpec are transcribed in
   ccp_spec.h with their ℕ arithmetic carried out in unsigned 128-bit integers (exact, since every
   intermediate value stays below 2^66).

   Each harness is checked for all 2^64-bit values of every argument (CBMC treats the
   nondeterministic inputs symbolically), together with --unsigned-overflow-check, which
   proves that the C implementation itself never wraps around. */
#include "ccp_spec.h"

size_t nondet_size_t(void);

void harness_route(void) {
  size_t df = nondet_size_t(), rf = nondet_size_t(), sh = nondet_size_t();
  size_t fm = nondet_size_t(), gm = nondet_size_t();
  __CPROVER_assert((u128)ccp_route_aid(df, rf, sh, fm, gm) == spec_route(df, rf, sh, fm, gm),
                   "ccp_route_aid = routeAidSpec");
}

void harness_donor(void) {
  size_t df = nondet_size_t(), rf = nondet_size_t(), fm = nondet_size_t();
  __CPROVER_assert((u128)ccp_route_aid_donor(df, rf, fm) == spec_donor(df, rf, fm),
                   "ccp_route_aid_donor = routeAidDonorSpec");
}

void harness_guard(void) {
  size_t cf = nondet_size_t(), ch = nondet_size_t(), id = nondet_size_t();
  size_t sh = nondet_size_t(), bn = nondet_size_t(), sn = nondet_size_t();
  size_t pn = nondet_size_t(), fm = nondet_size_t(), hm = nondet_size_t();
  size_t xm = nondet_size_t(), gm = nondet_size_t();
  int c = ccp_guard_tool_call(cf, ch, id, sh, bn, sn, pn, fm, hm, xm, gm) != 0;
  __CPROVER_assert(c == spec_guard(cf, ch, id, sh, bn, sn, pn, fm, hm, xm, gm),
                   "ccp_guard_tool_call = guardToolCallSpec");
}
