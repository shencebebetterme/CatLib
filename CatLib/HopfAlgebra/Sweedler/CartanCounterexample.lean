/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:31:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Sweedler.Hopf
public import CatLib.HopfAlgebra.Indicators.Coordinates
public import CatLib.HopfAlgebra.FiniteModuleRep.Semisimple
public import CatLib.FusionCategory.Integrals.CartanObstruction
public import CatLib.TensorCategory.Center.Finite

/-! # Failure of the unrestricted Cartan rank identity on the Sweedler category -/

@[expose] public section
noncomputable section
namespace CatLib.Sweedler
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u
variable (k : Type u) [Field k] [CharZero k]
local notation "H" => Sweedler k
local notation "RepH" => FiniteModuleRep k (H)

theorem detects (f : 𝟭 RepH ⟶ 𝟭 RepH) (zero : f.app (𝟙_ RepH) = 0) : f = 0 := by
  let R := regular k (H)
  let t : H := (f.app R).hom.hom (1 : H)
  have e (X : RepH) (v : X.V) : (f.app X).hom.hom v = X.ρ t v := by
    let i := (QuantumDouble.regularHomEquiv k (H) X).symm v
    have p := congrArg (fun j : R ⟶ X => j.hom.hom (1 : H)) (f.naturality i)
    change (f.app X).hom.hom (X.ρ 1 v) = X.ρ t v at p
    rwa [map_one] at p
  have c (w : H) : t*w=w*t :=
    (e R w).symm.trans (QuantumDouble.regular_apply k (H) (f.app R) w)
  obtain ⟨a,ha⟩ := center_scalar k t c
  have z : a = 0 := by
    have s := e (𝟙_ RepH) (1 : k)
    rw [zero,ha,map_smul,map_one (𝟙_ RepH).ρ] at s
    exact (mul_one a).symm.trans (show (a * 1 : k) = 0 from s.symm)
  rw [z,zero_smul] at ha
  apply NatTrans.ext
  funext X
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact (e X v).trans (by rw [ha,map_zero];rfl)

omit [CharZero k] in
theorem nonsemisimple : ¬∀ X : RepH, IsFiniteSemisimple X :=
  fun ss => no_inner_inverse k (exists_generalizedInverse k (H) ss (x k))

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid HopfIndicator.repFiniteTensor
variable [IsAlgClosed k]

/-- Shimizu, arXiv:1702.02425v1, Theorem 5.8. For the representation
category of H₄ the integrated center vanishes and the Cartan rank is positive,
independently of the normalization and projective covers. -/
theorem cartan_gap {I : RepH ⥤ Center (RepH)} (a : Center.forget (RepH) ⊣ I)
    {D : RepH} (d : IsTensorInvertible D) (v : Normalization k a D)
    [Fintype (SimpleClass (FiniteModuleRep k (Sweedler k)))] (P : SimpleProjectiveCovers (RepH)) :
    Module.finrank k (𝟙_ RepH ⟶ integrated k a v.element (I.obj (𝟙_ RepH)).1) = 0 ∧
      0 < (cartanOver k P).rank :=
  ⟨integrated_center_zero k a d v (nonsemisimple k) (detects k),cartan_positive k P⟩

/-- In particular all data in the counterexample exist. -/
theorem cartan_counterexample :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := RepH)
    letI := Fintype.ofFinite (SimpleClass (RepH))
    ∃ (I : RepH ⥤ Center (RepH)) (a : Center.forget (RepH) ⊣ I)
      (D : RepH) (_ : IsDistinguishedObject D) (v : Normalization k a D),
      Module.finrank k (𝟙_ RepH ⟶ integrated k a v.element (I.obj (𝟙_ RepH)).1) ≠
        (cartanOver k (SimpleProjectiveCovers.choose k (RepH))).rank := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := RepH)
  let := Fintype.ofFinite (SimpleClass (RepH))
  obtain ⟨I,a⟩ := CentralEnd.finiteAdjunction k (RepH)
  obtain ⟨D,d⟩ := exists_distinguishedObject k (RepH)
  obtain ⟨v⟩ := exists_normalization k a d
  obtain ⟨h,p⟩ := cartan_gap k a (d.isTensorInvertible k) v (SimpleProjectiveCovers.choose k (RepH))
  exact ⟨I,a,D,d,v,ne_of_eq_of_ne h p.ne⟩

end CatLib.Sweedler
