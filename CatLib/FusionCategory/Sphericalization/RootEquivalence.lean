/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:02:53 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootCover
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic

/-! # The additive category of the root cover

A phase is an action of the cyclic group of order `2N` on an object of the
base category. This equivalence of categories makes the exactness of the
forgetful functor transparent. The tensor product uses the lifts themselves.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory Limits
open QuarterCover (phase)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]

local notation "G" => Multiplicative (ZMod (2 * N))

/-- The cyclic action attached to a root. -/
def action (A : Cover C N) : G →* End A.obj where
  toFun g := End.of (phase A.lift) ^ g.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ A.order, pow_add]

theorem action_generator (A : Cover C N) :
    (action A (Multiplicative.ofAdd 1)).asHom = phase A.lift := by
  change (End.of (phase A.lift) ^ (1 : ZMod (2 * N)).val).asHom = _
  rw [ZMod.val_one'' (by have := NeZero.pos N; omega), pow_one]

theorem commute_pow {A B : Cover C N} (f : A ⟶ B) (k : ℕ) :
    (End.of (phase A.lift) ^ k).asHom ≫ f.1 =
      f.1 ≫ (End.of (phase B.lift) ^ k).asHom := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (Category.id_comp f.1).trans (Category.comp_id f.1).symm
  | succ k ih =>
    rw [pow_succ', pow_succ' (End.of (phase B.lift)), End.mul_asHom, End.mul_asHom]
    change (_ ≫ phase A.lift) ≫ _ = _ ≫ _ ≫ phase B.lift
    rw [Category.assoc, ← (hom_iff _).mp f.2, ← Category.assoc, ih, Category.assoc]

variable (C N)

/-- A cyclic diagram records the chosen phase. -/
def diagram : Cover C N ⥤ (SingleObj G ⥤ C) where
  obj A := SingleObj.functor (action A)
  map f := SingleObj.natTrans f.1 (fun a => commute_pow f a.toAdd.val)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (diagram C N).Full where
  map_surjective {A B} f := by
    let t : A.obj ⟶ B.obj := f.app (SingleObj.star G)
    have h : (action A (Multiplicative.ofAdd 1)).asHom ≫ t =
        t ≫ (action B (Multiplicative.ofAdd 1)).asHom :=
      f.naturality (SingleObj.toEnd G (Multiplicative.ofAdd 1)).asHom
    rw [action_generator, action_generator] at h
    exact ⟨⟨t, (hom_iff _).mpr h.symm⟩, NatTrans.ext (funext fun _ => rfl)⟩

instance : (diagram C N).Faithful where
  map_injective h := Subtype.ext (NatTrans.congr_app h (SingleObj.star G))

instance : (diagram C N).EssSurj where
  mem_essImage F := by
    let X := F.obj (SingleObj.star G)
    let ρ : G →* End X := (F.mapEnd _).comp (SingleObj.toEnd G).toMonoidHom
    let g : G := Multiplicative.ofAdd 1
    have gen (a : G) : g ^ a.toAdd.val = a := by
      apply Multiplicative.toAdd.injective
      simp [g]
    have hg : ρ g ^ (2 * N) = 1 := by
      rw [← map_pow, show g ^ (2 * N) = 1 by
        apply Multiplicative.toAdd.injective
        simp [g], map_one]
    let A := ofPhase X (ρ g) hg
    have h (a : G) : action A a = ρ a := by
      change End.of (phase (ofPhase X (ρ g) hg).lift) ^ a.toAdd.val = ρ a
      rw [ofPhase_phase]
      change ρ g ^ a.toAdd.val = ρ a
      rw [← map_pow, gen]
    refine ⟨A, ⟨NatIso.ofComponents (fun _ => Iso.refl X) ?_⟩⟩
    intro _ _ a
    change (action A a).asHom ≫ 𝟙 A.obj = 𝟙 X ≫ (ρ a).asHom
    rw [Category.id_comp, Category.comp_id]
    exact congrArg End.asHom (h a)

instance : (diagram C N).IsEquivalence := {}

/-- The abelian structure is inherited from cyclic diagrams. -/
instance : Abelian (Cover C N) := by
  letI : HasFiniteProducts (Cover C N) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (diagram C N)⟩
  exact abelianOfEquivalence (diagram C N)

instance : (forget C N).PreservesMonomorphisms where
  preserves f _ := by
    change Mono (((diagram C N).map f).app (SingleObj.star G))
    infer_instance

instance : (forget C N).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.1 := hf
    exact (isoMk (asIso f.1) f.2).isIso_hom

end CatLib.RootCover
