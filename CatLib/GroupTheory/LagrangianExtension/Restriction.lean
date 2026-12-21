/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:34:07 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionObstruction

/-! # Changing the quotient of a self-dual extension -/
@[expose] public section
noncomputable section
namespace CatLib.SelfDualExt
open ScalarCocycle
universe u
variable {A B C k : Type u} [CommGroup A] [CommGroup B] [CommGroup C] [Field k]
  {j l : scalarCocycles B (B →* kˣ)}

/-- Pull the extension back on the quotient, then push its kernel along the dual map. -/
def restrictFactor (f : A →* B) (j : scalarCocycles B (B →* kˣ)) :
    scalarCocycles A (A →* kˣ) :=
  ⟨fun x y => (j.val (f x) (f y)).comp f, by
    intro x y z
    apply MonoidHom.ext
    intro w
    change j.val (f (x*y)) (f z) (f w) * j.val (f x) (f y) (f w) =
      j.val (f y) (f z) (f w) * j.val (f x) (f (y*z)) (f w)
    rw [map_mul,map_mul]
    exact DFunLike.congr_fun (law j (f x) (f y) (f z)) (f w)⟩

theorem restrictFactor_congr (f : A →* B) (h : classes _ _ j = classes _ _ l) :
    classes _ _ (restrictFactor f j) = classes _ _ (restrictFactor f l) := by
  obtain ⟨s,hs⟩ := (classes_eq_iff j l).mp h
  refine (classes_eq_iff _ _).mpr ⟨fun x => (s (f x)).comp f,fun x y => ?_⟩
  dsimp only
  rw [map_mul f]
  exact MonoidHom.ext fun z => DFunLike.congr_fun (hs (f x) (f y)) (f z)

theorem exists_restriction (f : A →* B) (a : selfDualExt k B) :
    ∃ b : selfDualExt k A, ∀ j : scalarCocycles B (B →* kˣ), classes _ _ j = a.val →
      classes _ _ (restrictFactor f j) = b.val := by
  obtain ⟨j,t,h,e⟩ := a.property
  have g : SectionPairing (restrictFactor f j) (fun x y => t (f x) (f y)) :=
    ⟨fun x y => h.symm _ _, fun x y z => by
      rw [map_mul]
      exact h.mul _ _ _⟩
  exact ⟨⟨_,_,_,g,rfl⟩,fun _ d => restrictFactor_congr f (d.trans e.symm)⟩

def restrict (f : A →* B) : selfDualExt k B →* selfDualExt k A :=
  MonoidHom.mk' (fun a => (exists_restriction f a).choose) (by
    intro a b
    obtain ⟨j,_,_,e⟩ := a.property
    obtain ⟨l,_,_,d⟩ := b.property
    have v : classes _ _ (j*l) = (a*b).val := by rw [map_mul,e,d]; rfl
    apply Subtype.ext
    exact ((exists_restriction f (a*b)).choose_spec _ v).symm.trans
      ((map_mul (classes _ _) (restrictFactor f j) (restrictFactor f l)).trans
        (congrArg₂ (· * ·) ((exists_restriction f a).choose_spec _ e)
          ((exists_restriction f b).choose_spec _ d))))

theorem restrict_apply (f : A →* B) {a : selfDualExt k B} (h : classes _ _ j = a.val) :
    classes _ _ (restrictFactor f j) = (restrict f a).val :=
  (exists_restriction f a).choose_spec _ h

theorem restrict_comp (f : A →* B) (g : B →* C) (a : selfDualExt k C) :
    restrict f (restrict g a) = restrict (g.comp f) a := by
  obtain ⟨j,_,_,e⟩ := a.property
  have h : restrictFactor f (restrictFactor g j) = restrictFactor (g.comp f) j := rfl
  apply Subtype.ext
  rw [← restrict_apply f (restrict_apply g e), h,restrict_apply _ e]

@[simp] theorem restrict_id (a : selfDualExt k B) : restrict (MonoidHom.id B) a = a := by
  obtain ⟨_,_,_,e⟩ := a.property
  exact Subtype.ext ((restrict_apply _ e).symm.trans e)

def onTwo (f : A →* B) : twoTorsion A →* twoTorsion B :=
  (f.comp (twoTorsion A).subtype).codRestrict _ fun x => by
    change f x.val ^ 2 = 1
    rw [← map_pow,show x.val ^ 2 = 1 from x.property,map_one]

theorem obstruction_natural [IsAlgClosed k] (f : A →* B) (a : selfDualExt k B) :
    obstruction k A (restrict f a) = (obstruction k B a).comp (onTwo f) := by
  obtain ⟨j,_,_,e⟩ := a.property
  apply MonoidHom.ext
  intro x
  rw [obstruction_apply (restrict_apply f e),MonoidHom.comp_apply,obstruction_apply e]
  change _ / j.val (f 1) (f 1) (f x) = _
  rw [map_one]
  rfl

end CatLib.SelfDualExt
