/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:40:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FirstLayer
public import CatLib.CategoryTheory.Abelian.Coradical

/-! # The pointwise radical and the largest semisimple quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

local notation "S" => first M k

def head (X : M) : X ⟶ (tau k S).obj.obj X := (quotient k S).hom.app X
instance (X : M) : Epi (head k X) := quotient_app_epi k S X

/-- Kernel of the largest semisimple quotient, computed object by object. -/
def rad (M : Type*) [Category* M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M] :
    M ⥤ M where
  obj X := kernel (head k X)
  map {X Y} f := kernel.lift _ (kernel.ι (head k X) ≫ f) (by
    have e : f ≫ head k Y = head k X ≫ (tau k (first M k)).obj.map f :=
      (quotient k (first M k)).hom.naturality f
    rw [assoc,e,kernel.condition_assoc,zero_comp])
  map_id X := by ext; simp
  map_comp f g := by ext; simp

def inc (X : M) : (rad k M).obj X ⟶ X := kernel.ι (head k X)
instance (X : M) : Mono (inc k X) := inferInstanceAs (Mono (kernel.ι (head k X)))

@[reassoc] theorem natural {X Y : M} (f : X ⟶ Y) :
    (rad k M).map f ≫ inc k Y = inc k X ≫ f := by
  unfold rad inc
  simp

theorem kills {X Y : M} (ss : IsFiniteSemisimple Y) (f : X ⟶ Y) : inc k X ≫ f = 0 := by
  obtain ⟨g,e⟩ := factors k S ss f
  have p : head k X ≫ g = f := e
  rw [← p]
  exact (kernel.condition_assoc (head k X) g).trans (zero_comp ..)

theorem zero_iff (X : M) : IsZero ((rad k M).obj X) ↔ IsFiniteSemisimple X := by
  rw [show IsFiniteSemisimple X ↔ IsIso (head k X) from fixed k S X]
  change IsZero (kernel (head k X)) ↔ _
  rw [← Preadditive.mono_iff_isZero_kernel]
  exact ⟨fun _ => isIso_of_mono_of_epi _,fun _ => inferInstance⟩

theorem head_iff {X Y : M} (f : X ⟶ Y) [Epi f] :
    IsFiniteSemisimple Y ↔ inc k X ≫ f = 0 := by
  refine ⟨fun h => kills k h f,fun e => ?_⟩
  let g := Abelian.epiDesc (head k X) f e
  have : Epi g := epi_of_epi_fac (Abelian.comp_epiDesc (head k X) f e)
  exact (S).prop_of_epi g (tau_mem k S X)

instance rad_mono : (rad k M).PreservesMonomorphisms where
  preserves f := mono_of_mono_fac (natural k f)

instance rad_epi : (rad k M).PreservesEpimorphisms where
  preserves {X Y} f ep := by
    let p := (rad k M).map f
    let i := image.ι p ≫ inc k Y
    have e : inc k X ≫ f ≫ cokernel.π i = 0 := by
      rw [← assoc,← natural]
      change (p ≫ inc k Y) ≫ _ = _
      conv => lhs; arg 1; arg 1; rw [← image.fac p]
      rw [assoc,assoc,← assoc (image.ι p),cokernel.condition,comp_zero]
    have ss := (head_iff k (f ≫ cokernel.π i)).mpr e
    let r := Abelian.monoLift i (inc k Y) (kills k ss _)
    have s : r ≫ image.ι p = 𝟙 _ := by
      apply (cancel_mono (inc k Y)).mp
      rw [assoc,id_comp]
      exact Abelian.monoLift_comp i _ _
    have : Epi (image.ι p) := epi_of_epi_fac s
    exact epi_of_epi_fac (show 𝟙 _ ≫ p = factorThruImage p ≫ image.ι p by rw [id_comp,image.fac])


instance rad_additive : (rad k M).Additive where
  map_add {X Y} f g := by
    apply (cancel_mono (inc k Y)).mp
    rw [natural,Preadditive.comp_add,Preadditive.add_comp,natural,natural]

instance rad_linear : (rad k M).Linear k where
  map_smul {X Y} f r := by
    apply (cancel_mono (inc k Y)).mp
    rw [natural,Linear.comp_smul,Linear.smul_comp,natural]

/-- A pointwise radical cannot preserve finite colimits in a
nonsemisimple finite abelian category. -/
theorem semisimple_of_right_exact (h : PreservesFiniteColimits (rad k M)) (X : M) :
    IsFiniteSemisimple X := by
  obtain ⟨series⟩ := LocallyFinite.finite_length k X
  induction series with
  | zero z =>
    exact IsFiniteSemisimple.of_iso (show IsFiniteSemisimple (0 : M) from (S).prop_zero)
      (z.iso (isZero_zero _))
  | snoc T ht simple _ ih =>
    have e := ht.exact.map_of_epi_of_preservesCokernel (rad k M) ht.epi_g inferInstance
    have l := (zero_iff k _).mpr ih
    have r := (zero_iff k _).mpr (IsFiniteSemisimple.of_simple T.X₃)
    have : Epi ((rad k M).map T.f) := e.epi_f (r.eq_zero_of_tgt _)
    exact (zero_iff k _).mp (IsZero.of_epi_eq_zero _ (l.eq_zero_of_src ((rad k M).map T.f)))

/-- The inclusion is the intersection of all kernels of maps to simple
objects, equivalently the intersection of all maximal subobjects. -/
theorem factors_iff {X W : M} (a : W ⟶ X) :
    (∃ b, b ≫ inc k X = a) ↔ ∀ (L : M) [Simple L] (p : X ⟶ L), a ≫ p = 0 := by
  constructor
  · rintro ⟨b,rfl⟩ L inst p
    rw [assoc,kills k (IsFiniteSemisimple.of_simple L),comp_zero]
  intro h
  have e : a ≫ head k X = 0 := by
    obtain ⟨_,V,hs,⟨t⟩⟩ := show IsFiniteSemisimple _ from tau_mem k S X
    apply (cancel_mono t.hom).mp
    apply biproduct.hom_ext
    intro i
    rw [assoc,assoc,assoc,h,zero_comp]
  exact ⟨kernel.lift _ _ e,kernel.lift_ι _ _ _⟩

end CatLib.Loewy
