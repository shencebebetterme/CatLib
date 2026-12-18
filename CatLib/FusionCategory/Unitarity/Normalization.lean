/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:55:33 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Iteration

/-! # Killing the tensorator defect with one natural root -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

open UnitaryMonoidalCategory

/-- Multiplying a normal endomorphism by a central component preserves normality. -/
theorem normal_comp {B : Type*} [Category* B] [DaggerCategory B] {Z : B}
    (a : 𝟭 B ≅ 𝟭 B) (t : Z ⟶ Z) (ht : t ≫ dagger t = dagger t ≫ t) :
    (t ≫ a.inv.app Z) ≫ dagger (t ≫ a.inv.app Z) =
      dagger (t ≫ a.inv.app Z) ≫ t ≫ a.inv.app Z := by
  have c (f : Z ⟶ Z) : f ≫ a.inv.app Z = a.inv.app Z ≫ f :=
    a.inv.naturality f
  have d (f : Z ⟶ Z) : f ≫ dagger (a.inv.app Z) =
      dagger (a.inv.app Z) ≫ f := by
    simpa using congrArg dagger (c (dagger f)).symm
  rw [DaggerCategory.dagger_comp,Category.assoc,Category.assoc,← reassoc_of% (c (dagger _)),
    reassoc_of% (d t),reassoc_of% (c t),ht,← c (dagger t ≫ t),Category.assoc (dagger t)]

private theorem normal (a : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    let u := (a.hom.app X ⊗ₘ a.hom.app Y) ≫ a.inv.app (X ⊗ Y)
    u ≫ dagger u = dagger u ≫ u := by
  have h (W : C) : a.hom.app W ≫ dagger (a.hom.app W) =
      dagger (a.hom.app W) ≫ a.hom.app W :=
    (a.hom.naturality (X := W) (Y := W) (dagger (a.hom.app W))).symm
  let t := a.hom.app X ⊗ₘ a.hom.app Y
  have ht : t ≫ dagger t = dagger t ≫ t := by
    unfold t
    rw [tensor_dagger,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,h]
  exact normal_comp a t ht

variable {F : C ⥤ D} (h : PreservesDagger F)
include h

theorem boundary_normal (a : Aut (𝟭 C)) (X Y : C) :
    letI := CStarCategory.endAlgebra (F.obj (X ⊗ Y))
    Commute (boundary F X Y a) (star (boundary F X Y a)) := by
  let t := (a.asIso.hom.app X ⊗ₘ a.asIso.hom.app Y) ≫ a.asIso.inv.app (X ⊗ Y)
  apply End.ext
  change dagger (F.map t) ≫ F.map t = F.map t ≫ dagger (F.map t)
  rw [← h,← F.map_comp,← F.map_comp]
  exact congrArg F.map (normal a.asIso X Y).symm

variable [F.Monoidal] [F.Full]

theorem boundary_commute (a : Aut (𝟭 C)) (X Y : C) :
    Commute (boundary F X Y a) (defect F X Y) := by
  have n (f : X ⟶ X) (g : Y ⟶ Y) :
      F.map (f ⊗ₘ g) ≫ dagger (μ F X Y) = dagger (μ F X Y) ≫ (F.map f ⊗ₘ F.map g) := by
    have e := congrArg dagger (μ_natural F (dagger f) (dagger g))
    rw [← tensor_dagger,h,h,h] at e
    simpa only [DaggerCategory.dagger_comp,tensor_dagger,DaggerCategory.dagger_dagger] using e.symm
  let b := a.asIso.inv.app (X ⊗ Y)
  have c (f : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y)) : f ≫ F.map b = F.map b ≫ f := by
    have e := congrArg F.map (a.asIso.inv.naturality (F.preimage f))
    simpa only [Functor.id_map,F.map_comp,F.map_preimage] using e
  apply End.ext
  change (dagger (μ F X Y) ≫ μ F X Y) ≫ F.map ((a.asIso.hom.app X ⊗ₘ a.asIso.hom.app Y) ≫ b) =
    F.map ((a.asIso.hom.app X ⊗ₘ a.asIso.hom.app Y) ≫ b) ≫ dagger (μ F X Y) ≫ μ F X Y
  rw [F.map_comp,Category.assoc (F.map _),← c (dagger _ ≫ _),Category.assoc (dagger _),
    Category.assoc (dagger _),reassoc_of% n,μ_natural_assoc]

omit h [F.Monoidal] [F.Full] in
theorem power_cancel {A : Type*} [CStarAlgebra A] {v w : A} {d : ℕ}
    (hv : star v = v) (hn : Commute w (star w)) (hc : Commute w v)
    (e : w ^ (2*d) * v ^ d = 1) : (w * v * star w) ^ (2*d) = 1 := by
  have hd : Commute v (star w) := by simpa only [Commute,SemiconjBy,star_mul,hv] using congrArg star hc.eq
  have e' : v ^ d * star w ^ (2*d) = 1 := by simpa [hv] using congrArg star e
  rw [(hn.mul_left hd).mul_pow,hc.mul_pow,show v ^ (2*d) = v ^ d * v ^ d by rw [two_mul,pow_add],
    ← mul_assoc,e,one_mul,e']

omit h [F.Monoidal] [F.Full] in
/-- Normalization by a commuting normal operator whose even power cancels
a power of the positive square. -/
theorem coisometry_of_root {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]
    [CStarCategory B] {X Y : B} (f : X ⟶ Y) (w : End Y) {d : ℕ} (hd : 0 < d)
    (nw : letI := CStarCategory.endAlgebra Y
          Commute w (star w))
    (cw : Commute w (End.of (dagger f ≫ f)))
    (e : w ^ (2*d) * End.of (dagger f ≫ f) ^ d = 1) : IsCoisometry (f ≫ w.asHom) := by
  let := CStarCategory.endAlgebra Y
  let v := End.of (dagger f ≫ f)
  have hv : star v = v := by
    apply End.ext
    change dagger (dagger (f) ≫ f) = _
    rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger]
  have p := power_cancel hv nw cw e
  let u := f ≫ w.asHom
  have q : End.of (dagger u ≫ u) ^ (2*d) = 1 := by
    have r : End.of (dagger u ≫ u) = w * v * star w := by
      apply End.ext
      change dagger (f ≫ w.asHom) ≫ f ≫ w.asHom =
        dagger w.asHom ≫ (dagger (f) ≫ f) ≫ w.asHom
      simp only [DaggerCategory.dagger_comp,Category.assoc]
    rw [r,p]
  obtain ⟨g,hg⟩ := CStarCategory.comp_dagger_positive (dagger u)
  rw [DaggerCategory.dagger_dagger] at hg
  rw [hg] at q
  exact hg.trans (congrArg End.asHom (CStarCategory.torsion (End.of g) (by omega : 2*d ≠ 0) q))

variable [F.Faithful] [F.Additive] [F.Linear ℂ]

/-- One natural change of basis makes all tensor comparisons unitary.
The root need not be positive. Normality suffices. -/
theorem normalize : ∃ a : Aut (𝟭 C), ∀ X Y : C,
    IsCoisometry (μ F X Y ≫ (boundary F X Y a).asHom) := by
  obtain ⟨d,hd,a,ha⟩ := defect_power h
  obtain ⟨b,hb⟩ := natural_root (IsMultifusionCategory.semisimple (k := ℂ)) a⁻¹ (show 0 < 2*d by omega)
  refine ⟨b,fun X Y => ?_⟩
  let w := boundary F X Y b
  let v := defect F X Y
  have e : w ^ (2*d) * v ^ d = 1 := by
    unfold w v
    rw [← map_pow,hb,ha,← map_mul,inv_mul_cancel,map_one]
  exact coisometry_of_root _ w hd (boundary_normal h b X Y) (boundary_commute h b X Y) e

end CatLib.Unitary
