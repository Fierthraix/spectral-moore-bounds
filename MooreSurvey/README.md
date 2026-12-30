# Arithmetic survey through degree 1,000,000

This computation accompanies the Lean proof in ClosedMoore for [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). The theorem `SharpMoore.General.order_bound` and the field construction reduce the closed-interval answer to the stated tests. The large CSV is checked by two Python programs. Its entire contents have **not** been checked by Lean.

For every listed degree k this computation indicates v(k,θ) = 2(k(k−1)+1) throughout √(k−1) ≤ θ ≤ √k. The table records 18,590 such degrees and 319,404 exclusions. It includes the 58 degrees from 17 through 2,048 in the Lean table. It counts no degree whose k−1 fails to be a prime power. Missing degrees are inconclusive. No count of first discoveries is intended.

## Verification

Run `python3 -B check_survey.py` with Python 3.10+ and assertions enabled. The checker imports none of the generator's code. It checks primality by trial division, reconstructs the complete divisor list by pairing divisors below and above the square root of each of k and k−1, and rederives all residues using repeated squaring. It determines whether each is a nonsquare by quadratic reciprocity. The generator uses a smallest-factor sieve, products of prime powers, modular exponentiation and Euler's criterion. To regenerate the table, run `python3 -B survey.py` in a fresh copy. To compare with a binary matrix criterion, run `python3 -B DegreeScan.py 1000000`.

## Reading the table

The candidate order is 2m with m = k(k−1)+a and b = m/a. Every a > 1 up to k dividing k(k−1) needs an obstruction. Each row gives k, the prime and exponent for k−1, the maximum indicated by the exclusions and witness, a, test, prime modulus p, and the nonzero nonsquare residue. In the table below p ∥ t means p divides t exactly once.

| Rule | Required square modulo p | Applicable when |
|---|---|---|
| quotient | (k−a)^(b−1) k² | all |
| incidence | k^(m−b) (k−a)^(b−1) k² | p does not divide k |
| stack | (−1)^h (1−b) | p ∥ k and m+b=2h |
| project | (−1)^h (−a)^b | as above and p does not divide a |
| quotient-stack | (−1)^h (−a) and (−1)^h (−b) | p ∥ (k−a) and b+1=2h |

The formal implications are in `TestsOnly.lean`, `GeneralResidue.lean` and `GeneralObstruction.lean` in the accompanying ClosedMoore archive. [DegreeScan.md](DegreeScan.md) explains the arithmetic and the scope of a separate binary criterion.

