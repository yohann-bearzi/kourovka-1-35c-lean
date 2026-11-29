# A simple pro-orderable group (Kourovka Notebook, Problem 1.35(c))

This repository contains a Lean 4 proof that a simple pro-orderable group exists.

A group is *pro-orderable* (also called an *O\*-group*, or *fully orderable*) if every partial order
on it that is invariant under left and right multiplication extends to a linear order with the same
invariance. A. I. Mal'cev and L. Fuchs asked whether a simple group can have this property. The
question is Problem 1.35(c) of the [Kourovka Notebook](https://arxiv.org/abs/1401.0300).

## Priority

**The answer is not new.** No novelty is claimed for the existence result.

- V. Bagayoko, [*Ordered groups of formal series, and a conjugacy problem*](https://arxiv.org/abs/2509.09186)
  (September 2025), constructed a linearly ordered group in which any two positive elements are
  conjugate (Corollary 4.22; Remark 4.23 gives one whose elements form a set). Such a group is simple
  and pro-orderable: a conjugation-invariant semigroup without the identity cannot contain both a
  positive element `x` and a negative element `y`, because it would contain the conjugate `y⁻¹` of
  `x`. The survey of Bludov, Glass, Kopytov and Medvedev (2009) already notes that such a group would
  answer the question (comment on Problem 3.31).
- M. Lupini, [*Thompson's group F′ is an O\*-group*](https://doi.org/10.5281/zenodo.23419996) (preprint,
  16 October 2026), points this out and gives an explicit countable example, the commutator subgroup
  F′ of Thompson's group F: every bi-invariant partial order on F′ extends to one of four explicit
  linear orders.

The proof in this repository was found on 28 November 2026, before we knew of these two papers. It
uses a third group.

## Statement

[`Challenge.lean`](Challenge.lean) contains the two definitions and the statement. They are copied
from [`FormalConjectures/Kourovka/1_35c.lean`](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/Kourovka/1_35c.lean)
in `google-deepmind/formal-conjectures`. Only the namespace is different.

```lean
theorem Kourovka135c.kourovka_1_35c :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ProOrderable G
```

The theorem asserts existence. The stronger facts about the explicit group below are in the library
(`K135c.G`, the instance `IsSimpleGroup K135c.G`, `K135c.G_proOrderable`), but the statement that is
compared is only the one above. `Kourovka135c/Sanity.lean` proves that a nontrivial finite group is
never pro-orderable, and that the group used here is not commutative.

## The group

Let `E` be the group of order automorphisms of the real line. Let `G0` be the subgroup of those that
are the identity outside a bounded interval and that are linear, with slope a power of 2, on a right
neighbourhood and on a left neighbourhood of every point. By compactness these are the compactly
supported piecewise linear homeomorphisms with finitely many breakpoints and all slopes in `2^ℤ`. The
breakpoints are arbitrary real numbers. The group of the theorem is the commutator subgroup
`G = ⁅G0, G0⁆`.

## The proof

Notation: `x^g = g x g⁻¹`, and products are compositions.

1. **Simplicity** (`K135c.higman`). This is Higman's argument. If a subgroup is normalised by `G` and
   contains a nontrivial element of `G`, then it contains every commutator of `G0`. Every element of
   `G0` agrees on any given bounded interval with an element of `G` (`K135c.lift`), so invariance
   under `G` gives what is needed for `G0`.
2. **Four linear orders** (`K135c.linear_of_cone`). A nontrivial element of `G0` has a leftmost and a
   rightmost moved point. Its sign at the left end says whether it moves points just to the right of
   the leftmost moved point up or down. Its sign at the right end is defined in the same way. The
   elements with a fixed sign at a fixed end form the positive cone of a bi-invariant linear order.
3. **Reduction** (`K135c.main_cone`). Let `Q` be the strict positive cone of a bi-invariant partial
   order on `G`. It suffices to show that `Q` is contained in one of these four cones. Suppose not.
   Then `Q` contains an element with positive left sign and an element with positive right sign. A
   product of a conjugate of the first with the second has both signs positive (`K135c.combine`). In
   the same way `Q` contains the inverse of an element with both signs positive.
4. **Bumps** (`K135c.bump_of_pos`). If both signs of `x` are positive, then for some `g` in `G0` the
   product `x · x^g` is a *positive bump*: the identity outside an interval, and moving every
   interior point up. So `Q` contains a positive bump `y` and the inverse `u` of a positive bump.
5. **The contradiction** (`K135c.no_two_bumps`). From conjugates of `y` one builds a bump `Y` in `Q`
   on `(0, 3)`, and from conjugates of `u` an element `U` in `Q` supported in `[0, 3]`, such that
   `H = Y U` is the identity near 0 and near 3. Then `H` lies in `⁅Γ, Γ⁆`, where `Γ` is the group of
   elements of `G0` supported in some `[c, d]` inside `(0, 3)`. Choose `N ≥ 1` such that `T = Y^N`
   moves `c` beyond `d`. Then `Γ` commutes with `T^i Γ T^-i` for all `i ≥ 1`.
6. **Key lemma** (`K135c.key`). Let `Γ` be a subgroup of a group and let `T` be an element such that
   `Γ` commutes with `T^i Γ T^-i` for all `i ≥ 1`. Then for every `h` in `⁅Γ, Γ⁆`, the element `h T²`
   is a product of two conjugates of `T`. For one commutator this is an explicit identity
   (`K135c.one_comm`). The general case is an induction on the number of commutators.
7. **End.** By the key lemma, `H⁻ⁿ T²` with `n = 2N` is a product of two conjugates of `T`, so it lies
   in `Q`. Here `T² = Yⁿ`. Moving the factors `Y` of `Hⁿ = (Y U)ⁿ` to the left gives `Hⁿ = Yⁿ V` with
   `V` in `Q`. So `V⁻¹ = H⁻ⁿ Yⁿ` lies in `Q`, and `1 = V V⁻¹` lies in `Q`. This is impossible.

`K135c.G_proOrderable` combines steps 2 and 3.

## Files

| File | Content |
| --- | --- |
| `Challenge.lean` | the definitions and the statement, with `sorry` |
| `Solution.lean` | the same statement, proved |
| `Kourovka135c/Defs.lean` | the two definitions |
| `Kourovka135c/KeyLemma.lean` | step 6 |
| `Kourovka135c/PLGroup.lean` | supports, one-sided slopes, the groups `Γ a b` and `G0` |
| `Kourovka135c/Localize.lean` | moving points and intervals, the group `G` |
| `Kourovka135c/Signs.lean` | signs at the two ends |
| `Kourovka135c/Bumps.lean` | step 4 and properties of bumps |
| `Kourovka135c/MainCone.lean` | steps 3, 5 and 7 |
| `Kourovka135c/ProOrderable.lean` | steps 1 and 2, and the theorem about `G` |
| `Kourovka135c/Sanity.lean` | checks of the definition |

Build with Lean `v4.35.0` and Mathlib `v4.35.0`:

```bash
lake exe cache get
lake build
```

## Related work

- **V. Bagayoko** and **M. Lupini**, see [Priority](#priority). Lupini's proof has the same outline
  as the proof here: the four cones, the reduction to one-bump elements, and the matching of the end
  slopes. It then compares two one-bump elements with equal end slopes by a bounded drift estimate and
  by a bound on the commutator width of F′ due to Gal and Gismatullin. Step 6 above takes the place
  of that part. It does not use a bound on commutator width.
- **M. Lupini**, [*Order extension in Chehata's group*](https://doi.org/10.5281/zenodo.23838012)
  (31 October 2026), treats the group of all compactly supported piecewise linear homeomorphisms of
  the line, which contains the group used here.
- **M. Lupini**, [*Partial bi-orders and positive conjugacy in the derived Brown–Thompson
  groups*](https://doi.org/10.5281/zenodo.23834569) (1 November 2026), treats the groups F′ₙ.
- **N. Ya. Medvedev**, [*Partial orders on Dlab groups*](https://doi.org/10.1023/A:1010256703986),
  Algebra i Logika 40 (2001), 135–157 (English: Algebra and Logic 40 (2001), 75–86), describes the
  maximal partial orders of Dlab's groups. Step 4 above is close to an argument used there. The group
  `D_H(I)` of that paper allows infinitely many breakpoints. For `H` of rank 1 it has exactly four
  maximal partial orders. By our reading of the paper only two of them are linear, so this group is
  not pro-orderable. Lupini's paper on F′ draws the same conclusion.
- **C. G. Chehata**, [*An algebraically simple ordered group*](https://doi.org/10.1112/plms/s3-2.1.183),
  Proc. London Math. Soc. (3) 2 (1952), 183–197, gave a simple group with a bi-invariant linear order.
- **G. Higman**, [*On infinite simple permutation groups*](https://doi.org/10.5486/pmd.1954.3.3-4.06),
  Publ. Math. Debrecen 3 (1954), 221–226, is the source of the argument in step 1.
- The problem is also Problem 3.16 in V. V. Bludov, A. M. W. Glass, V. M. Kopytov, N. Ya. Medvedev,
  [*Unsolved problems in ordered and orderable groups*](https://arxiv.org/abs/0906.2621) (2009).

## How this was produced

The proof was found and formalised by an AI agent, Claude Opus 5.5 running in Claude Code, on
28 November 2026. A separate instance of the same model coordinated the work: it chose the pool of
problems, checked the written argument step by step, re-ran the Lean checks, searched for prior work,
ported the code to Lean 4.35 and wrote this text. Yohann Bearzi directed the work and is responsible
for this repository. **No mathematician has reviewed the proof.** The evidence for it is the Lean
proof.

## Licence

Apache License 2.0. The definitions and the statement are copied from
`google-deepmind/formal-conjectures`, Copyright 2026 The Formal Conjectures Authors, under the same
licence.
