/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:22 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Pairing
public import CatLib.TwoCategory.StateSum.Pivotal.SourceAction

/-! # Comparing the two sides of a cusp

For two strands `p q : A ⟶ X`, a cusp `q* ≫ p ≅ 𝟙 X` identifies
`p ⟶ q` with the endomorphisms of `𝟙 X`. The action of the left trace
of `q` on `p` factors through `q`, and its right trace is the identity.
We compare the two factorizations by cyclicity, without choosing a
decomposition of either strand into simples.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- Compare two endomorphisms `u ≫ v` and `x ≫ y` with equal nonzero
trace. If `y` is a multiple of `u`, their scalar actions on the opposite
hom spaces coincide and are nonzero. -/
theorem CyclicTrace.compare_factors {k : Type*} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] {V : Type*} [AddCommGroup V] [Module k V]
    (t : CyclicTrace k C V) {p q : C} (u : p ⟶ q) (v x : q ⟶ p) (y : p ⟶ q)
    {a b : k} {z : V} (nz : z ≠ 0) (hu : t.tr p (u ≫ v) = z)
    (hx : t.tr q (x ≫ y) = z) (h : ∃ r : k, y = r • u)
    (ha : ∀ w : q ⟶ p, (x ≫ y) ≫ w = a • w)
    (hb : ∀ w : p ⟶ q, (u ≫ v) ≫ w = b • w) :
    a = b ∧ a ≠ 0 := by
  constructor
  · apply smul_left_injective k nz
    have swap : u ≫ x ≫ y ≫ v = y ≫ x ≫ u ≫ v := by
      obtain ⟨r, rfl⟩ := h
      rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp]
    calc
      a • z = t.tr p (u ≫ (x ≫ y) ≫ v) := by rw [ha, Linear.comp_smul, map_smul, hu]
      _ = t.tr p ((y ≫ x) ≫ (u ≫ v)) := by rw [Category.assoc x, swap, Category.assoc y]
      _ = t.tr p (((u ≫ v) ≫ y) ≫ x) := by rw [t.cyclic, Category.assoc (u ≫ v)]
      _ = b • z := by rw [hb, Linear.smul_comp, map_smul, t.cyclic, hx]
  · intro e
    apply nz
    rw [← hx]
    apply t.trace_nilpotent (End.of (x ≫ y))
    refine ⟨2, ?_⟩
    apply End.ext
    rw [pow_two, End.mul_asHom, End.zero_asHom]
    change (x ≫ y) ≫ x ≫ y = 0
    rw [← Category.assoc, ha, e, zero_smul, Limits.zero_comp]

namespace TwoCategory.StateSum
open Bicategory
variable {B : Type*} [Bicategory B] {A X : B} {p q : A ⟶ X}

/-- Bend a coupon `p ⟶ q` onto the cusp `q* ≫ p ≅ 𝟙 X`. -/
def Ambi.cuspEquiv (d : Ambi q) (e : d.star ≫ p ≅ 𝟙 X) :
    (𝟙 X ⟶ 𝟙 X) ≃ (p ⟶ q) :=
  ((Iso.homCongr e.symm (Iso.refl _)).trans d.out.homEquiv₁.symm).trans
    (Iso.homCongr (Iso.refl _) (ρ_ q))

theorem Ambi.cuspEquiv_apply (d : Ambi q) (e : d.star ≫ p ≅ 𝟙 X) (z : 𝟙 X ⟶ 𝟙 X) :
    d.cuspEquiv e z =
      (λ_ p).inv ≫ d.out.unit ▷ p ≫ (α_ q d.star p).hom ≫ q ◁ (e.hom ≫ z) ≫ (ρ_ q).hom := by
  change 𝟙 p ≫ d.out.homEquiv₁.symm (e.hom ≫ z ≫ 𝟙 _) ≫ (ρ_ q).hom = _
  simp only [Category.comp_id, Category.id_comp, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Category.assoc]

/-- Inserting the left trace of `q` into `p` factors through the coupon
obtained by bending the cusp. -/
theorem Ambi.sourceAction_factor (d : Ambi q) (e : d.star ≫ p ≅ 𝟙 X) :
    ∃ v : q ⟶ p, sourceAction (d.left (𝟙 q)) p = d.cuspEquiv e (𝟙 _) ≫ v := by
  refine ⟨(ρ_ q).inv ≫ q ◁ e.inv ≫ (α_ q d.star p).inv ≫ d.back.counit ▷ p ≫ (λ_ p).hom, ?_⟩
  simp [Ambi.left, sourceAction, Ambi.cuspEquiv_apply]

/-- Taking right adjoints of `q* ≫ p ≅ 𝟙 X` gives the opposite cusp. -/
def Ambi.reverseCusp (dp : Ambi p) (dq : Ambi q) (qp : dq.star ≫ p ≅ 𝟙 X) :
    dp.star ≫ q ≅ 𝟙 X :=
  conjugateIsoEquiv (dq.back.comp dp.out) (Bicategory.Adjunction.id X) qp.symm

variable {P : Planar B} (c : Compatible P)

include c in
/-- The right trace of the inserted loop computes the right trace of the
cusp, which is the identity of `𝟙 X`. -/
theorem Compatible.cusp_trace (e : (P.dual q).star ≫ p ≅ 𝟙 X) :
    (P.dual p).right (sourceAction ((P.dual q).left (𝟙 q)) p) = 𝟙 (𝟙 X) := by
  rw [← c.right_star_comp, ← e.hom_inv_id, P.cyclic_right, e.inv_hom_id,
    (c.identity X).right]
  simp [Ambi.right, Ambi.identity, Bicategory.Adjunction.id]

variable {k : Type*} [Field k] [IsAlgClosed k] [∀ A X : B, Abelian (A ⟶ X)]
  [∀ A X : B, Linear k (A ⟶ X)] [LocallyFiniteSemisimple k B] [SimpleObject X]

/-- At a simple object `X`, the cusp coupon spans `p ⟶ q`. -/
theorem Ambi.cusp_spans (d : Ambi q) (e : d.star ≫ p ≅ 𝟙 X) (u : p ⟶ q) :
    ∃ r : k, u = r • d.cuspEquiv e (𝟙 _) := by
  let := LocallyFiniteSemisimple.finite (k := k) X X
  obtain ⟨z, rfl⟩ := (d.cuspEquiv e).surjective u
  obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id k z
  refine ⟨r, ?_⟩
  rw [← hr]
  simp only [Ambi.cuspEquiv_apply, Linear.comp_smul, LocallyLinear.whiskerLeft_smul,
    Linear.smul_comp]

include c in
/-- Two opposite cusps identify the scalar actions of the left traces on
their own strands. This applies even when neither strand is simple. -/
theorem Compatible.cusp (qp : (P.dual q).star ≫ p ≅ 𝟙 X) (pq : (P.dual p).star ≫ q ≅ 𝟙 X)
    {a b : k} (hp : sourceAction ((P.dual p).left (𝟙 p)) p = a • 𝟙 p)
    (hq : sourceAction ((P.dual q).left (𝟙 q)) q = b • 𝟙 q) :
    a = b ∧ a ≠ 0 := by
  obtain ⟨v, hv⟩ := (P.dual q).sourceAction_factor qp
  obtain ⟨y, hy⟩ := (P.dual p).sourceAction_factor pq
  apply (P.rightTrace k A X).compare_factors ((P.dual q).cuspEquiv qp (𝟙 _)) v
    ((P.dual p).cuspEquiv pq (𝟙 _)) y (id_nonzero (𝟙 X))
  · rw [← hv]
    exact c.cusp_trace qp
  · rw [← hy]
    exact c.cusp_trace pq
  · exact (P.dual q).cusp_spans qp y
  · intro w
    rw [← hy, sourceAction_naturality, hp, Linear.comp_smul, Category.comp_id]
  · intro w
    rw [← hv, sourceAction_naturality, hq, Linear.comp_smul, Category.comp_id]

include c in
/-- One cusp suffices for comparing both scalar actions, since the opposite
cusp follows by adjunction. -/
theorem Compatible.cusp_of_iso (qp : (P.dual q).star ≫ p ≅ 𝟙 X)
    {a b : k} (hp : sourceAction ((P.dual p).left (𝟙 p)) p = a • 𝟙 p)
    (hq : sourceAction ((P.dual q).left (𝟙 q)) q = b • 𝟙 q) :
    a = b ∧ a ≠ 0 :=
  c.cusp qp ((P.dual p).reverseCusp (P.dual q) qp) hp hq

end TwoCategory.StateSum
end CatLib
