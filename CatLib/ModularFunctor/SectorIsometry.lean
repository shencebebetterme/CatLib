/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:23 +08:00
-/
module

public import CatLib.ModularFunctor.SectorStabilization
public import CatLib.LinearAlgebra.IntegralForm.StablePresentation

/-! # Fixed-degree scalars from the free rank and linking pairing

A torsion pairing isometry and equality of free ranks give integral
congruence after adjoining signed diagonal blocks. Each stabilization
has a unique extension of every characteristic degree. Pullback through
the congruence thus matches the scalar in every sector. The correspondence
is asserted to exist and may depend on the congruence.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.GradedSurgery
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {ι κ G k L C : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    [CommGroup G] [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup L] [Fintype L] [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (r : RibbonStructure C) (hm : r.IsModular k) (γ : FusionGrading k C G)
    (q : PreMetricForm k L) (e : L ≃ SimpleClass C) (d : L →* G)
    (he : ∀ l, γ.degree (e l) = d l)
    (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep))
    (hd : ∀ l, ribbonSimpleDimensionOver k r (e l) = 1)
    (ht : ∀ l, twistScalar k r (e l) = (q.q l : k))
    {c : G} (hc : c * c = 1)
    (D : kˣ)

include he hmul hd ht hc

omit [CharZero k] in
theorem match_of_congruent (hA : A.IsSymm) (h : A.Congruent B) :
    ∃ F : {y : ι → G // IsCharacteristic A c y} ≃ {z : κ → G // IsCharacteristic B c z},
      ∀ y, surgerySector r hm γ D A y.val = surgerySector r hm γ D B (F y).val := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  let f := congruenceEquiv hA hc hp hq
  refine ⟨f.symm, fun y => ?_⟩
  obtain ⟨z,rfl⟩ := f.surjective y
  rw [f.symm_apply_apply]
  exact (surgerySector_congruence r γ q e d he hmul hd ht hm D hA hp hq z.val).symm

variable [Finite G]
    (htc : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
      (χ c : k) • 𝟙 _)
    (hD : (D : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)

include htc hD

theorem match_of_stable_congruence (hA : A.IsSymm) (hB : B.IsSymm)
    {m n : ℕ} {a : Fin m → ℤ} {b : Fin n → ℤ}
    (ha : ∀ i, IsUnit (a i)) (hb : ∀ j, IsUnit (b j))
    (h : Congruent (fromBlocks A 0 0 (diagonal a)) (fromBlocks B 0 0 (diagonal b))) :
    ∃ F : {y : ι → G // IsCharacteristic A c y} ≃ {z : κ → G // IsCharacteristic B c z},
      ∀ y, surgerySector r hm γ D A y.val = surgerySector r hm γ D B (F y).val := by
  let uo : LinearOrder (ι ⊕ Fin m) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let vo : LinearOrder (κ ⊕ Fin n) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [Subsingleton.elim (instDecidableEqSum : DecidableEq (ι ⊕ Fin m)) uo.toDecidableEq,
    Subsingleton.elim (instDecidableEqSum : DecidableEq (κ ⊕ Fin n)) vo.toDecidableEq] at h
  obtain ⟨F,hF⟩ := match_of_congruent r hm γ q e d he hmul hd ht hc D
    (hA.fromBlocks transpose_zero (isSymm_diagonal a)) h
  let u := stabilizationEquiv (A := A) (c := c) ha
  let v := stabilizationEquiv (A := B) (c := c) hb
  refine ⟨(u.trans F).trans v.symm, fun y => ?_⟩
  have h1 := surgerySector_stabilization r hm γ q e d he hmul hd ht hc htc D hD hA ha y.val
  have h2 := surgerySector_stabilization r hm γ q e d he hmul hd ht hc htc D hD hB hb
    (v.symm (F (u y))).val
  change surgerySector r hm γ D _ (v (v.symm (F (u y)))).val = _ at h2
  rw [v.apply_symm_apply] at h2
  exact h1.symm.trans ((hF (u y)).trans h2)

/-- Match all normalized sectors of presentations of equal free rank with
isometric torsion pairings. -/
theorem match_of_isometry {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {φ : (ι → ℤ) →+ X} {ψ : (κ → ℤ) →+ Y}
    {l : AddCommGroup.torsion X →+ AddCommGroup.torsion X →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion Y →+ AddCommGroup.torsion Y →+ AddCircle (1 : ℚ)}
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (hr : Module.finrank ℤ X = Module.finrank ℤ Y)
    (p : AddCommGroup.torsion X ≃+ AddCommGroup.torsion Y)
    (h : ∀ x y, l' (p x) (p y) = l x y) :
    ∃ F : {y : ι → G // IsCharacteristic A c y} ≃ {z : κ → G // IsCharacteristic B c z},
      ∀ y, surgerySector r hm γ D A y.val = surgerySector r hm γ D B (F y).val := by
  obtain ⟨_, _, _, _, ha, hb, hs⟩ := hl.stable_congruence hA hB hφ hψ hl' hr p h
  exact match_of_stable_congruence r hm γ q e d he hmul hd ht hc D htc hD hA hB ha hb hs

end CatLib.ModularFunctor.GradedSurgery
