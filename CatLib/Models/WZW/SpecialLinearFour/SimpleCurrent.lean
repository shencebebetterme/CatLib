/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:31:29 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.Dimensions
public import CatLib.Models.WZW.SpecialLinearFour.Phases
public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.Models.WZW.SymplecticFour.Charge

/-! # Rotation by the four simple currents in A₃ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

private theorem remove : ∀ i : Label,
    i = empty ∨ ∃ j, Adj j i ∧ boxes i = boxes j + 1 := by decide +kernel

private theorem growth : ∀ i j : Label,
    Adj i j → boxes j ≤ boxes i + 1 := by decide +kernel

private theorem boxes_le (f : Label ≃ Label) (unit : f empty = empty)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j) (i : Label) : boxes (f i) ≤ boxes i := by
  rcases remove i with rfl | ⟨j, h, e⟩
  · rw [unit]
  · have le := boxes_le f unit graph j
    exact (growth _ _ ((graph _ _).mpr h)).trans (by omega)
termination_by boxes i

private theorem sum_neighbors (f : Label ≃ Label)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j)
    (g : Label → ℕ) (hg : ∀ i, g (f i) = g i) (i : Label) :
    ∑ j ∈ neighbors (f i), g j = ∑ j ∈ neighbors i, g j := by
  symm
  apply Finset.sum_bij (fun j _ => f j)
  · intro j hj
    simpa [neighbors, graph] using hj
  · exact fun _ _ _ _ e => f.injective e
  · intro j hj
    obtain ⟨b, rfl⟩ := f.surjective j
    exact ⟨b, by simpa [neighbors, graph] using hj, rfl⟩
  · exact fun j _ => (hg j).symm

private def mark (i : Label) := 100 * boxes i + (neighbors i).card

private def second (i : Label) := ∑ j ∈ neighbors i, (mark j)^3
private def third (i : Label) := ∑ j ∈ neighbors i, (second j)^3

private def fourth (i : Label) := ∑ j ∈ neighbors i, (third j)^2

set_option maxHeartbeats 12000000 in
private theorem separate : ∀ i j : Label, mark i = mark j →
    third i = third j → fourth i = fourth j → i = j := by
  decide +kernel

/-- A graph automorphism fixing the vacuum fixes every vertex. -/
theorem graph_rigid (f : Label ≃ Label) (unit : f empty = empty)
    (graph : ∀ i j, Adj (f i) (f j) ↔ Adj i j) (i : Label) : f i = i := by
  have size (j : Label) : boxes (f j) = boxes j := by
    refine le_antisymm (boxes_le f unit graph j) ?_
    have g (a b) : Adj (f.symm a) (f.symm b) ↔ Adj a b := by
      simpa only [Equiv.apply_symm_apply] using (graph (f.symm a) (f.symm b)).symm
    simpa using boxes_le f.symm (f.symm_apply_eq.mpr unit.symm) g (f j)
  have m (j) : mark (f j) = mark j := by
    have card := sum_neighbors f graph (fun _ => 1) (fun _ => rfl) j
    simpa [mark, size] using congrArg (100 * boxes j + ·) card
  have v (j) : second (f j) = second j :=
    sum_neighbors f graph (fun k => (mark k)^3) (fun k => by rw [m]) j
  have w (j) : third (f j) = third j :=
    sum_neighbors f graph (fun k => (second k)^3) (fun k => by rw [v]) j
  exact separate (f i) i (m i) (w i)
    (sum_neighbors f graph (fun k => (third k)^2) (fun k => by rw [w]) i)



def K := labels current
def J := labels boson

theorem unitIso : Nonempty ((labels empty).rep ≅ 𝟙_ S) :=
  ⟨eqToIso (congrArg SimpleClass.rep labels_empty) ≪≫ fusionUnitClassRepIso ℂ⟩

theorem K_fpDim : fusionFPDim ℂ K.rep = 1 := by
  change dim current = 1
  rw [dim_eq,show coeff current = (1,0,0,0) by decide]; simp [val]

theorem K_invertible : IsTensorInvertible K.rep :=
  tensorInvertible_of_fusionFPDim_sq ℂ K (by rw [K_fpDim,one_pow])

private def act : Label ≃ Label :=
  let := K_invertible.isEquivalence_tensorRight
  (labels.trans (SimpleClass.equivOfEquivalence (tensorRight K.rep).asEquivalence)).trans labels.symm

private def actIso (a : Label) : (labels (act a)).rep ≅ (labels a).rep ⊗ K.rep :=
  let := K_invertible.isEquivalence_tensorRight
  eqToIso (congrArg SimpleClass.rep (labels.apply_symm_apply _)) ≪≫
    SimpleClass.mapRepIso (tensorRight K.rep) (labels a)

private theorem act_graph (a b : Label) : Adj (act a) (act b) ↔ Adj a b := by
  let := K_invertible.isEquivalence_tensorRight
  let F := tensorRight K.rep
  let e := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := (labels b).rep)
    (Y := (labels vector).rep ⊗ (labels a).rep)) ⟨F.map_injective, F.map_surjective⟩
  have eq := e.finrank_eq.trans (Linear.homCongr ℂ (actIso b).symm
    ((α_ (labels vector).rep (labels a).rep K.rep) ≪≫
      whiskerLeftIso (labels vector).rep (actIso a).symm)).finrank_eq
  rw [vector_fusion, vector_fusion] at eq
  split_ifs at eq <;> simp_all

private theorem act_empty : act empty = current := by
  let unit : (labels empty).rep ≅ 𝟙_ S :=
    (eqToIso (congrArg SimpleClass.rep labels_empty)) ≪≫ fusionUnitClassRepIso ℂ
  let e := actIso empty ≪≫ whiskerRightIso unit K.rep ≪≫ λ_ K.rep
  exact labels.injective (by simpa [K] using SimpleClass.of_eq_iff.mpr ⟨e⟩)


private theorem act_rotate (a : Label) : act a = rotate a := by
  let back := fun i => rotate (rotate (rotate i))
  let f : Label ≃ Label := act.trans ⟨back, rotate, rotate_four, rotate_four⟩
  have unit : f empty = empty := by
    change back (act empty) = _
    rw [act_empty]
    exact rotate_four empty
  have g (i j) : Adj (f i) (f j) ↔ Adj i j :=
    (adj_rotate _ _).trans ((adj_rotate _ _).trans ((adj_rotate _ _).trans (act_graph i j)))
  have h : back (act a) = a := graph_rigid f unit g a
  exact (rotate_four _).symm.trans (congrArg rotate h)

theorem K_tensor (a : Label) : Nonempty (K.rep ⊗ (labels a).rep ≅ (labels (rotate a)).rep) :=
  ⟨(β_ _ _) ≪≫ (actIso a).symm ≪≫ eqToIso (congrArg (fun i => (labels i).rep) (act_rotate a))⟩

def flip (a : Label) := rotate (rotate a)
theorem flip_empty : flip empty = boson := by decide

theorem J_tensor (a : Label) : Nonempty (J.rep ⊗ (labels a).rep ≅ (labels (flip a)).rep) :=
  ⟨whiskerRightIso (K_tensor current).some.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (K_tensor a).some ≪≫ (K_tensor (rotate a)).some⟩

theorem J_ne_unit : J ≠ fusionUnitClass ℂ := by
  rw [← labels_empty]
  exact labels.injective.ne (show boson ≠ empty by decide)

theorem J_fpDim : fusionFPDim ℂ J.rep = 1 := by
  change dim boson = 1
  rw [dim_eq,show coeff boson = (1,0,0,0) by decide]; simp [val]

theorem J_invertible : IsTensorInvertible J.rep :=
  tensorInvertible_of_fusionFPDim_sq ℂ J (by rw [J_fpDim,one_pow])

theorem J_square : Nonempty (J.rep ⊗ J.rep ≅ 𝟙_ S) :=
  ⟨(J_tensor boson).some ≪≫ eqToIso (congrArg (fun a => (labels a).rep)
    (show flip boson = empty by decide)) ≪≫ unitIso.some⟩

theorem J_twist : R.θ.hom.app J.rep = 𝟙 _ := by
  have h : boson.twist = 1 := (twist_eq_one_iff _).mpr (.inr (.inl rfl))
  rw [← twistScalar_smul_id ℂ R J, J,labels,(quantumModel typeA 4).twistScalar_eq,h,one_smul]
  rfl

theorem J_self : (β_ J.rep J.rep).hom = 𝟙 _ :=
  S_positive.self_braiding_eq_id J J_fpDim J_twist

abbrev T : S := (𝟙_ S) ⊞ J.rep

@[instance_reducible] def regular : MonObj T := BosonAlgebra.algebra J_square.some J_self
attribute [local instance] regular

theorem regular_etale : IsConnectedEtaleAlgebraObject ℂ T := by
  apply BosonAlgebra.connectedEtale J_square.some J_self
  rintro ⟨u⟩
  let : Simple (𝟙_ S) := FusionCategory.simpleUnit ℂ
  exact J_ne_unit (J.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ⟨u⟩))

theorem regular_fpDim {A : S} (e : A ≅ (𝟙_ S) ⊞ J.rep) : fusionFPDim ℂ A = 2 := by
  let := Fintype.ofEquiv Label labels
  refine (fusionFPDim_iso ℂ e).trans
    ((fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ S) J.rep) biprod.total).trans ?_)
  rw [fusionFPDim_unit, J_fpDim, one_add_one_eq_two]



end CatLib.WZW.SpecialLinearFour
