/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:57:38 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FiniteCopower
public import CatLib.CategoryTheory.Abelian.DeligneHomTensor

/-! # Copowers by a finite-dimensional vector-space-valued functor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteCopower
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type*) [Field k] {A C : Type*} [Category* A] [Category.{v} C]
  [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  (F : A ⥤ ModuleCat.{v} k) [∀ X, Module.Finite k (F.obj X)] (U : C)

/-- Apply the vector spaces and maps of `F` to the fixed object `U` by finite copowers. -/
def ofFunctor : A ⥤ C where
  obj X := obj k (F.obj X) U
  map {X Y} f := desc k ((ι k (F.obj Y) U).comp (F.map f).hom)
  map_id X := hom_ext k fun x => by simp [ι_desc]
  map_comp f g := hom_ext k fun x => by simp [ι_desc_assoc, ι_desc, -Category.assoc, F.map_comp]

@[reassoc] theorem ι_ofFunctor_map {X Y : A} (f : X ⟶ Y) (x : F.obj X) :
    ι k (F.obj X) U x ≫ (ofFunctor k F U).map f = ι k (F.obj Y) U (F.map f x) :=
  ι_desc k _ _

instance [Preadditive A] [F.Additive] : (ofFunctor k F U).Additive where
  map_add := fun {X Y f g} => hom_ext k fun x => by
    simp [ι_ofFunctor_map, Preadditive.comp_add]

instance [Preadditive A] [Linear k A] [F.Linear k] : (ofFunctor k F U).Linear k where
  map_smul := fun {X Y f} a => hom_ext k fun x => by
    simp [ι_ofFunctor_map, Linear.comp_smul]

/-- An existing colimit of vector spaces remains a colimit of their copowers.
Only the spaces in the chosen functor have to be finite dimensional. -/
instance {J : Type*} [Category* J] (K : J ⥤ A) [PreservesColimit K F] :
    PreservesColimit K (ofFunctor k F U) where
  preserves {c} hc := by
    let L := isColimitOfPreserves F hc
    let (j : J) : Module.Finite k ((K ⋙ F).obj j) := inferInstanceAs (Module.Finite k (F.obj (K.obj j)))
    let probe (s : Cocone (K ⋙ ofFunctor k F U)) : Cocone (K ⋙ F) :=
      { pt := ModuleCat.of k (U ⟶ s.pt)
        ι := { app := fun j => ModuleCat.ofHom (homEquiv k (F.obj (K.obj j)) U s.pt (s.ι.app j))
               naturality := fun i j a => by
                 apply ModuleCat.hom_ext
                 ext x
                 change ι k _ U ((F.map (K.map a)) x) ≫ s.ι.app j = ι k _ U x ≫ s.ι.app i
                 rw [← ι_ofFunctor_map, Category.assoc]
                 exact congrArg (_ ≫ ·) (s.w a) } }
    refine ⟨{ desc := fun s => desc k (L.desc (probe s)).hom
              fac := fun s j => hom_ext k fun x => ?_
              uniq := fun s f h => hom_ext k fun x => ?_ }⟩
    · change (ι k _ U x ≫ (ofFunctor k F U).map (c.ι.app j) ≫ _) = _
      rw [ι_ofFunctor_map_assoc, ι_desc]
      exact congrArg (fun t : (K ⋙ F).obj j ⟶ ModuleCat.of k (U ⟶ s.pt) => t.hom x) (L.fac (probe s) j)
    · have e : ModuleCat.ofHom (homEquiv k (F.obj c.pt) U s.pt f) = L.desc (probe s) := by
        apply L.hom_ext
        intro j
        rw [L.fac]
        apply ModuleCat.hom_ext
        ext y
        change ι k _ U ((F.map (c.ι.app j)) y) ≫ f = ι k _ U y ≫ s.ι.app j
        rw [← ι_ofFunctor_map, Category.assoc]
        exact congrArg (_ ≫ ·) (h j)
      exact (congrArg (fun t : F.obj c.pt ⟶ ModuleCat.of k (U ⟶ s.pt) => t.hom x) e).trans (ι_desc k _ _).symm

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (ofFunctor k F U) :=
  ⟨fun _ _ _ => { preservesColimit := fun {K} => inferInstanceAs (PreservesColimit K (ofFunctor k F U)) }⟩

omit [Linear k C] in
/-- A copower of a nonzero object vanishes precisely in dimension zero. -/
theorem isZero_iff_finrank_eq_zero (V : Type*) [AddCommGroup V] [Module k V]
    [Module.Finite k V] (hU : ¬ IsZero U) :
    IsZero (obj k V U) ↔ Module.finrank k V = 0 := by
  constructor
  · intro zero
    by_contra n
    let i : Fin (Module.finrank k V) := ⟨0, Nat.pos_of_ne_zero n⟩
    let f := biproduct.ι (fun _ : Fin (Module.finrank k V) => U) i
    exact hU (IsZero.of_mono_eq_zero f (zero.eq_zero_of_tgt f))
  · intro n
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext'
    intro i
    have := i.isLt
    omega

end CatLib.FiniteCopower
