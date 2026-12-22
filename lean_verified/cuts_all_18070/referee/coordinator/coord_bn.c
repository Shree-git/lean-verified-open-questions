/* Coordinator check for arXiv 2612.18070 (Problem in Section 1.3).
 * Exact B(n) for odd n = 2k+1 from first principles, WITHOUT the note's code.
 * Fact used (elementary, re-derived in the README): for a bisection (X, X^c) with |X| = k,
 *   e(X,X^c) + e(X^c,X) = k(k+1),  e(X,X^c) - e(X^c,X) = 2 * sum_{v in X} (d^+(v) - k),
 * so B(T) depends only on the score sequence, and by Landau's theorem
 *   B(n) = k(k+1)/2 - max over score sequences of  min_{|X|=k} |sum_{v in X} (d^+(v)-k)|.
 * This program enumerates ALL score sequences (Landau) with a subset-sum bitset per level.
 * Usage: coord_bn n   (n odd, n <= 23)
 * Output: number of score sequences (compare OEIS A000571), mu_max, B(n), one maximising sequence.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 5            /* 320 bits of sums; offset 160 */
#define OFF 160
typedef struct { uint64_t w[W]; } bs;
static int n, k; static long long total;
static bs dp[26][13];  /* dp[level][j] = sums of centred scores of j chosen among first level */
static int seq[26], best[26]; static int mu_max = -1; static unsigned long long count = 0;
static inline void shl(bs *r, const bs *a, int s){ /* r |= a shifted by s (s may be negative) */
  if (s >= 0){ int ws = s >> 6, b = s & 63;
    for (int i = W-1; i >= ws; i--){ uint64_t v = a->w[i-ws] << b; if (b && i-ws-1 >= 0) v |= a->w[i-ws-1] >> (64-b); r->w[i] |= v; } }
  else { s = -s; int ws = s >> 6, b = s & 63;
    for (int i = 0; i + ws < W; i++){ uint64_t v = a->w[i+ws] >> b; if (b && i+ws+1 < W) v |= a->w[i+ws+1] << (64-b); r->w[i] |= v; } }
}
static void rec(int i, int lo, long long sum){
  if (i == n){
    if (sum != total) return;
    count++;
    const bs *f = &dp[n][k]; int mu = -1;
    for (int t = 0; t <= k*k; t++){ int p = OFF + t, q = OFF - t;
      if (((f->w[p>>6] >> (p&63)) & 1) || ((f->w[q>>6] >> (q&63)) & 1)){ mu = t; break; } }
    if (mu < 0){ fprintf(stderr, "internal error: empty sum set\n"); exit(3); }
    if (mu > mu_max){ mu_max = mu; memcpy(best, seq, sizeof(seq)); }
    return;
  }
  int rem = n - i;
  for (int s = lo; s <= n-1; s++){
    long long ns = sum + s;
    if (ns < (long long)(i+1)*i/2) continue;               /* Landau */
    /* remaining rem-1 scores are >= s and <= n-1; total must be reachable */
    if (ns + (long long)(rem-1)*s > total) break;
    if (ns + (long long)(rem-1)*(n-1) < total) continue;
    seq[i] = s; int p = s - k;
    int jm = (i+1 < k) ? i+1 : k;
    dp[i+1][0] = dp[i][0];
    for (int j = 1; j <= jm; j++){ dp[i+1][j] = dp[i][j]; shl(&dp[i+1][j], &dp[i][j-1], p); }
    rec(i+1, s, ns);
  }
}
int main(int argc, char **argv){
  if (argc != 2){ fprintf(stderr, "usage: coord_bn n\n"); return 2; }
  n = atoi(argv[1]); if (n < 3 || n > 23 || n % 2 == 0){ fprintf(stderr, "n must be odd, 3..23\n"); return 2; }
  k = (n-1)/2; total = (long long)n*(n-1)/2;
  if (k*k >= OFF - 1){ fprintf(stderr, "bitset too small\n"); return 2; }
  memset(dp, 0, sizeof(dp)); dp[0][0].w[OFF>>6] = 1ULL << (OFF & 63);
  rec(0, 0, 0);
  /* B(n) = k(k+1)/2 - mu_max; excess over baseline n^2/8 - n/4 + sqrt(n)/2 equals (d - sqrt n)/2 + 1/8, d = k - 2 mu_max */
  printf("n=%d sequences=%llu mu_max=%d B=%d d=%d best=", n, count, mu_max, k*(k+1)/2 - mu_max, k - 2*mu_max);
  for (int i = 0; i < n; i++) printf("%d%s", best[i], i+1<n ? "," : "\n");
  return 0;
}
