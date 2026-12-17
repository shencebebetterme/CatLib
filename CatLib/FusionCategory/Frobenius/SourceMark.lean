/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:29:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralSums
public import CatLib.FusionCategory.Frobenius.TargetLift

/-! # Marking target objects by a source object and its comparison

Products carry the tensor product of the chosen lifts. The norm of
the comparison between two such source objects is thus the norm of
an identity. Duals may use any chosen presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}

structure SourceMark (F : D ⥤ E) (X : E) where
  src : D
  iso : F.obj src ≅ X

namespace SourceMark

variable {F : D ⥤ E} [F.Monoidal] {X Y Z W : E}
    (n : SourceNorm q w)

def one (F : D ⥤ E) [F.Monoidal] : SourceMark F (𝟙_ E) := ⟨𝟙_ D,(εIso F).symm⟩

def tensor (x : SourceMark F X) (y : SourceMark F Y) : SourceMark F (X ⊗ Y) :=
  ⟨x.src ⊗ y.src,(μIso F x.src y.src).symm ≪≫ (x.iso ⊗ᵢ y.iso)⟩

def Good (x : SourceMark F X) (y : SourceMark F Y) (f : X ⟶ Y) : Prop :=
  ∃ g : x.src ⟶ y.src, n.r g ≤ 1 ∧ F.map g ≫ y.iso.hom = x.iso.hom ≫ f

section
omit [FusionCategory k E] [F.Monoidal]

theorem good_iff (x : SourceMark F X) (y : SourceMark F Y) (f : X ⟶ Y) :
    Good n x y f ↔ ∃ g : x.src ⟶ y.src, n.r g ≤ 1 ∧
      F.map g = x.iso.hom ≫ f ≫ y.iso.inv := by
  simp only [Good,← Category.assoc,Iso.eq_comp_inv]

theorem identity (x : SourceMark F X) : Good n x x (𝟙 X) :=
  ⟨𝟙 x.src,n.id_le _,by rw [F.map_id,Category.id_comp,Category.comp_id]⟩

theorem comp {x : SourceMark F X} {y : SourceMark F Y} {z : SourceMark F Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Good n x y f) (hg : Good n y z g) :
    Good n x z (f ≫ g) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨u ≫ v,(n.comp_le _ _).trans (mul_le_one' hu hv),by
    rw [F.map_comp,Category.assoc,ev,← Category.assoc,eu,Category.assoc]⟩

end

theorem prod {x : SourceMark F X} {y : SourceMark F Y}
    {z : SourceMark F Z} {t : SourceMark F W} {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : Good n x y f) (hg : Good n z t g) :
    Good n (x.tensor z) (y.tensor t) (f ⊗ₘ g) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨u ⊗ₘ v,(n.tensor_le _ _).trans (mul_le_one' hu hv),?_⟩
  simp only [tensor,Iso.trans_hom,Iso.symm_hom,μIso_inv,tensorIso_hom,map_tensor,
    Category.assoc,μ_δ_assoc,tensorHom_comp_tensorHom,eu,ev]

abbrev DualOver (F : D ⥤ E) := ∀ ⦃X⦄, SourceMark F X → SourceMark F (Xᘁ : E)

/-- The complex specialization used by the center construction. -/
abbrev Dual {A H : Type 1} [Category.{0} A] [Category.{0} H] [FusionCategory ℂ H]
    (J : A ⥤ H) := DualOver (k := ℂ) J

variable (d : DualOver (k := k) F)

def tags : TargetTags k E where
  Tag := SourceMark F
  unit := one F
  tensor := tensor
  dual := fun x => d x

def image (A : D) : (tags d).Obj :=
  (tags d).word (X := F.obj A) (show SourceMark F _ from ⟨A,Iso.refl _⟩)

def source {A : (tags d).Obj} (h : (tags d).Word A) : SourceMark F ((tags d).eval.obj A) :=
  (tags d).get h

def Lifts {A B : (tags d).Obj} (f : A ⟶ B) : Prop :=
  ∃ (ha : (tags d).Word A) (hb : (tags d).Word B),
    Good n (source d ha) (source d hb) ((tags d).eval.map f)

theorem lifts_word (x : SourceMark F X) (y : SourceMark F Y) (f : X ⟶ Y) :
    Lifts n d (InducedCategory.homMk f : (tags d).word x ⟶ (tags d).word y) ↔ Good n x y f :=
  ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨(tags d).word_mem x,(tags d).word_mem y,h⟩⟩


theorem on_words {motive : ∀ {A : (tags d).Obj}, (tags d).Word A → Prop}
    (h : ∀ {X} (x : SourceMark F X), motive ((tags d).word_mem x))
    {A : (tags d).Obj} (ha : (tags d).Word A) : motive ha := by
  suffices ∀ h : (tags d).Word A, motive h from this ha
  rw [← (tags d).recover ha]
  exact fun _ => h (source d ha)

theorem source_tensor {A B : (tags d).Obj} (ha : (tags d).Word A) (hb : (tags d).Word B) :
    source d ((tags d).tensor_mem ha hb) = (source d ha).tensor (source d hb) := by
  revert B hb
  induction ha using on_words d with
  | h x =>
    intro B hb
    induction hb using on_words d with
    | h y => rfl

theorem id_lifts {A : (tags d).Obj} (ha : (tags d).Word A) : Lifts n d (𝟙 A) :=
  ⟨ha,ha,identity n _⟩

theorem comp_lifts {A B C : (tags d).Obj} {f : A ⟶ B} {g : B ⟶ C}
    (hf : Lifts n d f) (hg : Lifts n d g) : Lifts n d (f ≫ g) := by
  obtain ⟨ha,hb,u⟩ := hf
  obtain ⟨_,hc,v⟩ := hg
  exact ⟨ha,hc,comp n u v⟩

theorem prod_lifts {A B C H : (tags d).Obj} {f : A ⟶ B} {g : C ⟶ H}
    (hf : Lifts n d f) (hg : Lifts n d g) : Lifts n d (f ⊗ₘ g) := by
  obtain ⟨ha,hb,u⟩ := hf
  obtain ⟨hc,ht,v⟩ := hg
  refine ⟨(tags d).tensor_mem ha hc,(tags d).tensor_mem hb ht,?_⟩
  rw [source_tensor d ha hc,source_tensor d hb ht]
  exact prod n u v

end SourceMark
end CatLib.Frobenius
