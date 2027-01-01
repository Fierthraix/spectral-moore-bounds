# Spectral Moore maxima for almost all integer degrees

Local proof checkpoint, 31 December 2026. No public changes.

Let q be prime and k = q+1. Write P = 2(q²+q+1) and U = 2k². Let v(k,b) denote the maximum order of a connected simple k-regular graph with second adjacency eigenvalue at most b, counted with multiplicity in descending order. Items 1–5 and 7 count prime predecessors q. Items 6 and 8–13 apply to arbitrary integer degrees k.

## Main conclusions

1. For almost every prime q ≡ 1 mod 4, v(k,b) = P simultaneously for √q ≤ b ≤ √k. The maximizers are precisely incidence graphs of projective planes of order q. This gives a **lower relative density of at least 1/2** for the exact interval. See [Density.md](Density.md) and [Endpoint.lean](Endpoint.lean).
2. For a **lower relative density at least 1/2 + A > 87%**, the value at √k is U if there is an affine plane of order k, and P otherwise. Below √k in this interval the value is P. Here A is Artin's constant. This is a two-value classification. The proof does not decide whether affine planes exist at arbitrary orders divisible by four. See [Dichotomy.lean](Dichotomy.lean), [DichotomyDensity.lean](DichotomyDensity.lean) and [ArtinProduct.lean](ArtinProduct.lean).
3. For a **lower relative density greater than 94%**, the maximum at √k is in the list P, P+16, U. This restricts the possibilities. It supplies no example attaining the intermediate value. See [ListDensity.lean](ListDensity.lean) and [Frequencies.md](Frequencies.md).
4. For **almost every prime q**, every order larger than P attainable in this interval is U, U−2, or 2(k(k−1)+a), where 1 < a < k−1 is an odd square dividing k. The order U−2 is never maximal for k ≥ 17. See [PrimeShape.lean](PrimeShape.lean) and [TopOrders.lean](TopOrders.lean).
5. Given any function H from natural numbers to natural numbers with H(k) tending to infinity, for almost every prime q the maximum at √k is either U or belongs to [P,P+H(k)] and equals P modulo 16. The exceptional set can depend on H. See [WindowDensity.lean](WindowDensity.lean).
6. For **every integer degree k ≥ 17**, a maximum at √k smaller than 2k² falls short by at least twice the least integer h such that h(h+1) ≥ 2k. This includes degrees with composite k−1. See [JumpBounds.lean](JumpBounds.lean) and [BaerGap.lean](BaerGap.lean).
7. For **almost every prime q**, every graph at the intermediate orders in item 4 has faithful action on its twin classes. Any compatible partition into equal cells has square cell size and square cell count per class. See [Symmetry.md](Symmetry.md).
8. Write Δ(k) = 2k² − v(k,√k). Uniformly for X ≥ 1 and T ≥ 0, the number of integers 17 ≤ k ≤ X with **0 < Δ(k) ≤ 2k/(T+2)** is **at most C X/(T+1)** with an absolute constant C. Consequently for every natural-valued T(k) tending to infinity, the degrees with 0 < Δ(k) ≤ 2k/(T(k)+2) have natural density zero. The same holds using T(X). See [AllDegrees.md](AllDegrees.md) and [LogFree.lean](LogFree.lean).
9. For every fixed ε > 0, almost all degrees k ≡ 1 or 2 mod 4 satisfy **v(k,√k) < 2k(k−1)+εk**. At arbitrary degrees a positive linear excess outside density zero requires the top order, or k ≡ 3 mod 4 and the primitive Pythagorean triple described in [Typical.md](Typical.md). See [Typical.lean](Typical.lean). Item 12 strengthens this to a classification of even the smallest positive excesses.
10. For fixed T ≥ 0, the **upper natural density** of degrees with 0 < Δ(k) ≤ 2k/(T+2) is bounded by both **4.9 per million** and 64/(1350(T+1)^(7/2)). This is a bound on a limsup. It does not assert attainment. See [TypicalDensity.lean](TypicalDensity.lean) and the [Euclidean argument](Euclidean.md).
11. For every fixed ε > 0 the upper natural density of degrees with **2k(k−1)+εk ≤ v(k,√k) < 2k²** is at most **0.001184935**. The proof bounds the density of the entire Pythagorean arithmetic family. No existence of graphs realizing that family is inferred. See [FullExcess.lean](FullExcess.lean), [FullBracket.lean](FullBracket.lean) and [Typical.md](Typical.md).

12. Set K = k(k−1). For **almost every integer k**, if v(k,√k) > 2K, it is one of the following. The top order U requires k ≡ 0,3 mod 4 and an affine plane of order k. Each remaining possibility has the form 2(K+a), 1 ≤ a < k−1. In residues 0 and 1, a must be an odd square dividing K. In residue 3, write k=xn², a=xt² for a primitive triple s²+t²=n² with 4 dividing s, 1<t<n, x ≡ 3 mod 4 and s²x ≡ 1 mod t². See [WholeClasses.lean](WholeClasses.lean) and the [proof of the classification](Weighted.md).
13. In particular, for almost every k ≡ 2 mod 4, **every feasible graph has order at most 2K**. For any fixed allowance H(k) tending to infinity, for almost every k ≡ 0,1 mod 4 the maximum is either U or at most **2K+H(k)**. No monotonicity is required. These are density statements over the integers. They need separate arguments for sparse sequences such as prime predecessors.

The original target is [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). Compare [Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3) and [Gupta's final discussion](https://arxiv.org/pdf/2611.00591#page=15). The full all-degree problem remains open. The search found no matching density theorem. No historical priority is claimed. The geometric completion argument has classical antecedents, as explained in [Beyond.md](Beyond.md).

## Verification

All thirteen statements above are theorems in Lean 4.36.0 with no external search or conjectural input. The project uses the [earlier graph proof](https://github.com/Fierthraix/spectral-moore-bounds/tree/98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd/ClosedMoore), keeping the ordered-eigenvalue and equality portion of Maxima.lean and omitting the finite degree list. The pinned manifest uses Lean Pool fe4ae180880786344abaeff253be34ce33a7915b and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The clean source build used warnings as errors and preinstalled pinned dependencies. A separate Lean kernel replay started from external Mathlib imports, rejected project axioms, replayed each local module's private payload and verified the resulting declaration types. The trust base includes the standard Lean kernel and external dependencies.

* Replay.txt records 246 modules, 4,026 logical declarations, zero skipped.
* Axioms.txt records 949 named declarations with only propext, Classical.choice and Quot.sound. Inspect Audit.lean for the full list.
* SHA256SUMS covers the files except the manifest itself. Compiled artifacts are excluded.

To inspect the recorded audit without Lean, run `python3 -B verify.py`. To rebuild with the pinned dependencies available, run

```sh
export LEAN_NUM_THREADS=2
python3 -B verify.py --rebuild
python3 -B recheck_kernel.py
```

An offline installation can instead use `python3 -B offline.py` with the pinned Lean on PATH and the external dependency libraries on LEAN_PATH. It rebuilds all modules with one worker, compares a fresh axiom report, and reruns the separate kernel replay.

