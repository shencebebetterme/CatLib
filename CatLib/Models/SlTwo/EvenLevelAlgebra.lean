/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:34:40 +08:00
-/
module

public import CatLib.Models.SlTwo.ExtensionSeries
public import CatLib.FusionCategory.FusionChannels.LineTrees
public import CatLib.FusionCategory.TwoSummandAlgebra.Separable

/-! # A simple-current algebra at every positive even level

The self-duality loop of the highest weight has value one. Hence its
canonical contraction defines an associative multiplication on the sum
of that line and the unit even when the simple current is a fermion.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.EvenLevel
open CategoryTheory MonoidalCategory Limits FusionChannels
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (k : ℕ)
abbrev J := line k (Fin.last k)
def cap : J k ⊗ J k ⟶ 𝟙_ (SU2 k) := (channels k).lineProj (Fin.last k) (Fin.last k) 0

theorem cap_ne : cap k ≠ 0 := by
  intro z
  have e := (channels k).lineIncl_proj (k:=ℂ) (Fin.last k) (Fin.last k) 0
  rw [show (channels k).lineProj (k:=ℂ) (Fin.last k) (Fin.last k) 0 = 0 from z,comp_zero,
    ite_eq_left (by simp)] at e
  exact id_nonzero (line k 0) e.symm

theorem output (i : Weight k) : (channels k).allows (Fin.last k) (Fin.last k) i ↔ i = 0 := by
  constructor
  · intro h
    have a := (allows_iff k _ _ _).mp h
    simp only [fusion,fusionCoeff,Fin.val_last] at a
    split at a
    · exact Fin.ext (by change i.val = 0; omega)
    · contradiction
  · rintro rfl
    exact (allows_vacuum k _ _).mpr rfl

theorem coefficient (even : Even k) (i : Weight k) :
    (data k).F (Fin.last k) (Fin.last k) (Fin.last k) (Fin.last k) i 0 =
      if i=0 then 1 else 0 := by
  by_cases e : i=0
  · subst i
    have d : qdim k (Fin.last k) = 1 := by
      rw [qdim_def,sMatrix_symm,show Fin.last k = (0 : Weight k).rev by ext; simp,
        sMatrix_reflect]
      simp
    have t := (data k).vacuum (Fin.last k)
    rw [d,Complex.ofReal_one,one_mul,Fin.val_last,even.neg_one_pow] at t
    exact t.trans (ite_eq_left rfl).symm
  · rw [ite_eq_right e]
    by_contra n
    have s := (data k).supported _ _ _ _ _ _ n
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at s
    exact e ((output k i).mp s.1.1.1)

theorem contraction (even : Even k) :
    cap k ▷ J k ≫ (λ_ (J k)).hom =
      (α_ (J k) (J k) (J k)).hom ≫ J k ◁ cap k ≫ (ρ_ (J k)).hom := by
  let x := Fin.last k
  have l : (λ_ (J k)).hom = (channels k).lineProj 0 x x := (channels k).leftUnitorHom_line _
  have r : (ρ_ (J k)).hom = (channels k).lineProj x 0 x := (channels k).rightUnitorHom_line _
  rw [l,r]
  change (channels k).leftLineProj (k:=ℂ) x x x x 0 =
    assocHom (data k).recoupling _ _ _ ≫ (channels k).rightLineProj x x x x 0
  apply (channels k).lineTriple_ext
  intro i
  have z : (channels k).allows x x 0 := by simp
  have u : (channels k).allows 0 x x := by simp [allows_iff]
  have v : (channels k).allows x 0 x := by simp [allows_iff]
  rw [leftLineProj_apply _ _ _ _ _ _ _ z u,component_comp,
    rightLineProj_assoc _ _ _ _ _ _ _ _ z v]
  change _ = (data k).F x x x x i 0 • _
  rw [coefficient k even]
  split <;> simp

def algebra (even : Even k) : Mon (SU2 k) :=
  let := TwoSummandAlgebra.algebra (cap k) 0 (by simp) (by simpa using contraction k even)
  ⟨(𝟙_ (SU2 k)) ⊞ J k⟩

theorem simple_regular (pos : 0 < k) (even : Even k) :
    Simple (RightModules.regular (algebra k even).X) := by
  refine TwoSummandAlgebra.simple_regular ?_ (cap k) 0 (cap_ne k) (by simp) (by simpa using contraction k even)
  rintro ⟨e⟩
  let := FusionCategory.simpleUnit (C:=SU2 k) ℂ
  have h : labels k (Fin.last k) = labels k 0 := SimpleClass.of_eq_iff.mpr ⟨e⟩
  have t := (labels k).injective h
  simp at t
  omega

theorem separable (pos : 0 < k) (even : Even k) :
    IsSeparableAlgebraObject (algebra k even).X := by
  let := simple_regular k pos even
  exact Frobenius.separable_of_simple_regular ℂ _

theorem connected (pos : 0 < k) (even : Even k) :
    Module.finrank ℂ (𝟙_ (SU2 k) ⟶ (algebra k even).X) = 1 := by
  let := simple_regular k pos even
  exact Frobenius.connected_of_simple_regular ℂ _

theorem rank (pos : 0 < k) (even : Even k) :
    Nat.card (SimpleClass (RightModules (algebra k even).X)) = k/2+2 := by
  apply rank_fork pos even _ (separable k pos even)
  intro a
  let t : (labels k (Fin.last k)).rep ≅ J k := SimpleClass.repOfIso (J k)
  let e : (𝟙_ (SU2 k)) ⊞ (labels k (Fin.last k)).rep ≅ (algebra k even).X :=
    biprod.mapIso (Iso.refl _) t
  exact (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq.trans
    (mult_pair (Fin.last k) (by intro h; have v := congrArg Fin.val h; simp at v; omega) a)

end CatLib.SlTwo.SU2.EvenLevel
