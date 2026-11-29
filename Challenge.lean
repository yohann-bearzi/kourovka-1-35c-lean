/-
Copyright (c) 2026 Yohann Bearzi. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.

The two definitions and the statement are copied from `FormalConjectures/Kourovka/1_35c.lean` in
`google-deepmind/formal-conjectures`, Copyright 2026 The Formal Conjectures Authors,
Apache License, Version 2.0. Only the namespace is different.
-/
module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.Defs.Unbundled

/-!
# Kourovka Notebook, Problem 1.35(c)

A. I. Mal'cev and L. Fuchs asked: do there exist simple pro-orderable groups? A group is
pro-orderable (also called an $O^*$-group, or fully orderable) if each of its partial orderings can
be extended to a linear ordering. All orderings are invariant under left and right multiplication.

The theorem below answers the question: yes.
-/

@[expose] public section

namespace Kourovka135c

/-- A relation on a group is bi-invariant if it is preserved by both left and
right multiplication. -/
def IsBiInvariant (G : Type*) [Group G] (r : G → G → Prop) : Prop :=
  (∀ g a b, r a b → r (g * a) (g * b)) ∧
  (∀ g a b, r a b → r (a * g) (b * g))

/--
`ProOrderable G` means every bi-invariant partial order extends to a
bi-invariant linear order.
-/
def ProOrderable (G : Type*) [Group G] : Prop :=
  ∀ r : G → G → Prop,
    IsPartialOrder G r →
    IsBiInvariant G r →
    ∃ s : G → G → Prop,
      IsLinearOrder G s ∧ IsBiInvariant G s ∧ ∀ x y, r x y → s x y

/-- There is a simple pro-orderable group.

`IsSimpleGroup G` says that `G` is nontrivial and that its only normal subgroups are the trivial
subgroup and `G`. The relation `r` in `ProOrderable` is a non-strict partial order. The trivial
partial order, equality, is allowed. So a pro-orderable group has a bi-invariant linear order, and a
nontrivial finite group is never pro-orderable. -/
theorem kourovka_1_35c :
    ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ProOrderable G := by
  sorry

end Kourovka135c
