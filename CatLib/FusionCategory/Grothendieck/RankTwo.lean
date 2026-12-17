/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:29:24 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionRing.RankTwo.NormalForm
public import CatLib.FusionRing.RankTwo.OddRank
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Quadratic presentations of rank-two Grothendieck rings -/

@[expose] public section

namespace CatLib.RankTwo

open CategoryTheory
open scoped Classical

/-- The Grothendieck ring of any rank-two fusion category over an algebraically
closed field is one of the quadratic based rings. The generator corresponds to
the class of the nonunit simple object in the universal Grothendieck ring. -/
theorem grothendieck_normal_form (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (hrank : Fintype.card (SimpleClass C) = 2) :
    ∃ (x : SimpleClass C) (n : ℕ) (f : K n ≃+* GrothendieckRing C),
      x ≠ fusionUnitClass k ∧ f QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  obtain ⟨x, n, f, hx, hf⟩ := based_normal_form (fusionBasedRingData (C := C) k)
    (fusionUnitClass k) (fusionClassBasis_unit k) hrank
  refine ⟨x, n, f.trans (grothendieckFusionEquiv k).symm, hx, ?_⟩
  apply (grothendieckFusionEquiv k).injective
  simpa [grothendieckFusionEquiv_of, fusionObjectClass_rep] using (show f QuadraticAlgebra.omega = fusionClassBasis k x from hf)

/-- In particular a fusion category of odd rank admits no unital Grothendieck ring
map from a nonpointed rank-two rule. -/
theorem category_coefficient_eq_zero_of_odd_rank
    (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] (hr : Odd (Fintype.card (SimpleClass C)))
    (n : ℕ) (f : K n →+* GrothendieckRing C) : n = 0 :=
  coefficient_eq_zero_of_odd_ringHom (simpleBasis k) hr n f

/-- A rank-two fusion category whose Grothendieck ring acts on an odd-rank
free abelian group has the pointed Grothendieck ring. More generally the
target of the ring map may be any odd-rank integral algebra. -/
theorem classification_of_odd_ringHom
    (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category C] [FusionCategory k C] [Fintype (SimpleClass C)] (hr : Fintype.card (SimpleClass C) = 2)
    {ι R : Type*} [Fintype ι] [Ring R] (b : Module.Basis ι ℤ R) (hodd : Odd (Fintype.card ι))
    (g : GrothendieckRing C →+* R) :
    ∃ (x : SimpleClass C) (f : K 0 ≃+* GrothendieckRing C),
      x ≠ fusionUnitClass k ∧ f QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  obtain ⟨x, n, f, hx, hf⟩ := grothendieck_normal_form k C hr
  obtain rfl := coefficient_eq_zero_of_odd_ringHom b hodd n (g.comp f.toRingHom)
  exact ⟨x, f, hx, hf⟩

end CatLib.RankTwo
