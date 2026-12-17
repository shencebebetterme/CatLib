/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:33:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceOrbit
public import CatLib.CategoryTheory.Semisimple.SupportedObjects

/-! # Finite semisimplicity of a multifusion block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

/-- Left support is detected by tensoring with the complementary
quotient of the unit, just as for right support. -/
theorem mem_row_iff (X : A) : IsIso (u.i ▷ X) ↔ IsZero (cokernel u.i ⊗ X) := by
  have hs : (ShortComplex.cokernelSequence u.i).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (inferInstanceAs (Mono u.i)) (inferInstanceAs (Epi (cokernel.π u.i)))
  let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  have ht := hs.map_of_exact (tensorRight X)
  let : Mono (u.i ▷ X) := ht.mono_f
  let : Epi (cokernel.π u.i ▷ X) := ht.epi_g
  constructor
  · intro e
    exact IsZero.of_epi_eq_zero (cokernel.π u.i ▷ X)
      (ht.exact.epi_f_iff.mp (inferInstanceAs (Epi (u.i ▷ X))))
  · intro z
    let : Epi (u.i ▷ X) := ht.exact.epi_f_iff.mpr (z.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi _

private theorem serre_intersection (S T : ObjectProperty A) [S.IsSerreClass] [T.IsSerreClass] :
    (S ⊓ T).IsSerreClass where
  prop_of_mono f _ h := ⟨S.prop_of_mono f h.1, T.prop_of_mono f h.2⟩
  prop_of_epi f _ h := ⟨S.prop_of_epi f h.1, T.prop_of_epi f h.2⟩
  prop_X₂_of_shortExact h x y :=
    ⟨S.prop_X₂_of_shortExact h x.1 y.1, T.prop_X₂_of_shortExact h x.2 y.2⟩

/-- Simultaneous support on two given unit summands is a Serre class. -/
scoped instance serre : (P).IsSerreClass := by
  let := (tensorLeftAdjunction (cokernel u.i) (cokernel u.i)ᘁ).isRightAdjoint
  let S := ObjectProperty.inverseImage (IsZero (C := A)) (tensorLeft (cokernel u.i))
  have e : (P) = S ⊓ column v := by
    funext X
    exact propext (and_congr_left' (mem_row_iff u X))
  rw [e]
  exact serre_intersection S (column v)

theorem simple_underlying (J : M) [Simple J] : Simple J.obj := by
  constructor
  intro Y f _
  let Y' : M := ⟨Y, (P).prop_of_mono f J.property⟩
  let f' : Y' ⟶ J := (P).homMk f
  let : Mono f' := (P).ι.mono_of_mono_map (show Mono ((P).ι.map f') from inferInstanceAs (Mono f))
  change IsIso ((P).ι.map f') ↔ (P).ι.map f' ≠ 0
  rw [isIso_iff_of_reflects_iso f' (P).ι, ne_eq, (P).ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]

theorem simple (J : M) [Simple J.obj] : Simple J :=
  @Functor.simple_of_simple_obj _ _ _ _ _ _ (P).ι _ _ _ _ J (inferInstanceAs (Simple J.obj))

theorem semisimple (X : M) : IsFiniteSemisimple X := by
  obtain ⟨n,V,hV,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) X.obj
  let W (i : Fin n) : M := ⟨V i, block_of_retract u v
    (⟨biproduct.ι V i ≫ e.inv, e.hom ≫ biproduct.π V i, by simp⟩ : Retract (V i) X.obj)
    X.property⟩
  let (i : Fin n) : Simple (W i).obj := hV i
  exact ⟨n,W,fun i => simple u v (W i),⟨(P).ι.preimageIso (e ≪≫ ((P).ι.mapBiproduct W).symm)⟩⟩

theorem finite : FiniteAbelianCategory ℂ M := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := A)
  let (i : SimpleClass M) : Simple i.rep.obj := simple_underlying u v i.rep
  let L (i : SimpleClass M) := SimpleClass.of i.rep.obj
  have inj : Function.Injective L := by
    intro i j h
    obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
    simpa using SimpleClass.of_eq_iff.mpr ⟨(P).isoMk (X := i.rep) (Y := j.rep) e⟩
  let := Finite.of_injective L inj
  exact FiniteAbelianCategory.ofSemisimple ℂ _ (semisimple u v)

end CatLib.Frobenius.LocalBlock
