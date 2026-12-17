/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:37:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidPlacement
public import CatLib.Modular.RibbonTwistLevel
public import CatLib.CategoryTheory.Abelian.SimpleComponents
import Mathlib.Data.ZMod.QuotientGroup

/-! # Finite choices of framed embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

def twist (X : C) : Aut X := ⟨r.θ.app X⟩

theorem twist_level [Fintype (SimpleClass C)] (X : C) :
    twist r X ^ ribbonTwistLevel r = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply hom_ext_from_simple ℂ
  intro i f
  have step (n : ℕ) :
      f ≫ ((twist r X)^n).asIso.hom = (twistScalar ℂ r i)^n • f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : f ≫ (twist r X).asIso.hom = twistScalar ℂ r i • f := by
        refine (r.θ.hom.naturality f).trans ?_
        erw [← twistScalar_smul_id ℂ r i,Linear.smul_comp,Functor.id_map,Category.id_comp]
      rw [pow_succ',Aut.mul_asIso,Iso.trans_hom,← Category.assoc,ih,
        Linear.smul_comp,e,smul_smul,pow_succ]
  rw [step,(ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _),one_smul]
  exact (Category.comp_id f).symm

theorem twist_torsion (X : C) : IsOfFinOrder (twist r X) := by
  let := SimpleClass.fintype ℂ C
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨ribbonTwistLevel r,ribbonTwistLevel_pos r,twist_level r X⟩

def frames (T : C) : Slots T := fun X =>
  if h : Nonempty (Retract X T) then
    Set.range (fun z : Subgroup.zpowers (twist r X) => z.val.asIso.hom ≫ h.some.i)
  else ∅

theorem frames_finite (X : C) : (frames r T X).Finite := by
  unfold frames
  split
  · have : Finite (Subgroup.zpowers (twist r X)) := finite_zpowers.mpr (twist_torsion r X)
    exact Set.finite_range _
  · exact Set.finite_empty

theorem frames_split (X : C) (i : X ⟶ T) (hi : i ∈ frames r T X) :
    ∃ j, i ≫ j = 𝟙 _ := by
  unfold frames at hi
  split at hi
  · rename_i h
    obtain ⟨z,rfl⟩ := hi
    refine ⟨h.some.r ≫ z.val.asIso.inv,?_⟩
    rw [Category.assoc,← Category.assoc h.some.i,h.some.retract,Category.id_comp,
      Iso.hom_inv_id]
  · contradiction

theorem frames_twist (X : C) {i : X ⟶ T} (h : i ∈ frames r T X) :
    r.θ.hom.app X ≫ i ∈ frames r T X ∧ r.θ.inv.app X ≫ i ∈ frames r T X := by
  change (twist r X).asIso.hom ≫ i ∈ frames r T X ∧ (twist r X).asIso.inv ≫ i ∈ frames r T X
  unfold frames at h ⊢
  by_cases he : Nonempty (Retract X T) <;> simp only [he,dite_true,dite_false] at h ⊢
  · obtain ⟨z,rfl⟩ := h
    let t : Subgroup.zpowers (twist r X) := ⟨_,Subgroup.mem_zpowers _⟩
    exact ⟨⟨z*t,Category.assoc _ _ _⟩,⟨z*t⁻¹,Category.assoc _ _ _⟩⟩
  · contradiction


attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_color (A : Word C) :
    ∃ U : C, ∀ T : C, Retract U T → ∀ m : ℕ, ∃ n f, Place (frames r T) m A n f := by
  induction A with
  | nil => exact ⟨𝟙_ C,fun T _ m => ⟨_,_,.nil _⟩⟩
  | atom X =>
    refine ⟨X,fun T e m => ?_⟩
    have h : (frames r T X).Nonempty := by
      rw [frames,dite_eq_left (show Nonempty (Retract X T) from ⟨e⟩)]
      exact Set.range_nonempty _
    obtain ⟨i,hi⟩ := h
    exact ⟨_,_,.atom _ _ hi⟩
  | pair A B ha hb =>
    obtain ⟨U,hU⟩ := ha
    obtain ⟨V,hV⟩ := hb
    refine ⟨U ⊞ V,fun T e m => ?_⟩
    let u : Retract U (U ⊞ V) := ⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
    let v : Retract V (U ⊞ V) := ⟨biprod.inr,biprod.snd,biprod.inr_snd⟩
    obtain ⟨k,i,hi⟩ := hU T (u.trans e) m
    obtain ⟨n,j,hj⟩ := hV T (v.trans e) k
    exact ⟨_,_,hi.pair hj⟩

end CatLib.Frobenius.Alexander
