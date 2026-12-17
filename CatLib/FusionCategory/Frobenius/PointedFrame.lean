/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:46:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleSplitting
public import CatLib.FusionCategory.Frobenius.FiniteLines
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Finite families of simple summands in pointed categories

The summands may repeat or overlap. A resolution of the identity makes
them spanning, while allowing the family to be enlarged under transport.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] {X Y Z : C}

structure Frame (Y : C) where
  I : Type
  [finite : Fintype I]
  obj : I → C
  [simple : ∀ i, Simple (obj i)]
  inc : ∀ i, obj i ⟶ Y
  proj : ∀ i, Y ⟶ obj i
  total : ∑ i, proj i ≫ inc i = 𝟙 Y

attribute [instance] Frame.finite Frame.simple

namespace Frame

theorem exists_frame (Y : C) : Nonempty (Frame Y) := by
  obtain ⟨m,s,⟨e⟩⟩ := exists_rep_decomposition ℂ Y
  let P (i : Fin m) := (s i).rep
  refine ⟨⟨Fin m,P,
    fun i => biproduct.ι P i ≫ e.inv,fun i => e.hom ≫ biproduct.π P i,?_⟩⟩
  simp only [Category.assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π P _)]
  rw [← Preadditive.sum_comp,biproduct.total]
  simp

def unit : Frame (𝟙_ C) where
  I := Unit
  obj _ := 𝟙_ C
  simple _ := FusionCategory.simpleUnit ℂ
  inc _ := 𝟙 _
  proj _ := 𝟙 _
  total := by simp

variable (pt : IsPointedTensorCategory (C := C))

def tensor (F : Frame X) (H : Frame Y) : Frame (X ⊗ Y) where
  I := F.I × H.I
  obj p := F.obj p.1 ⊗ H.obj p.2
  simple p := by
    let := (pt _ (F.simple p.1)).isEquivalence_tensorLeft
    exact simple_obj (tensorLeft (F.obj p.1)) _
  inc p := F.inc p.1 ⊗ₘ H.inc p.2
  proj p := F.proj p.1 ⊗ₘ H.proj p.2
  total := by
    simp only [Fintype.sum_prod_type,tensorHom_comp_tensorHom]
    simp only [MonoidalCategory.tensorHom_def,
      ← Preadditive.comp_sum,← whiskerLeft_sum,H.total,whiskerLeft_id,Category.comp_id,
      ← sum_whiskerRight,F.total,id_whiskerRight]

def Carries (F : Frame X) (H : Frame Y) (a : X ⟶ Y) : Prop :=
  ∀ i, ∃ j, ∃ e : F.obj i ≅ H.obj j, F.inc i ≫ a = e.hom ≫ H.inc j

theorem identity (F : Frame X) : F.Carries F (𝟙 _) :=
  fun i => ⟨i,Iso.refl _,by simp⟩

theorem Carries.comp {F : Frame X} {H : Frame Y} {K : Frame Z} {a : X ⟶ Y} {b : Y ⟶ Z}
    (ha : F.Carries H a) (hb : H.Carries K b) : F.Carries K (a ≫ b) := by
  intro i
  obtain ⟨j,e,h⟩ := ha i
  obtain ⟨k,d,t⟩ := hb j
  exact ⟨k,e ≪≫ d,by rw [← Category.assoc,h,Category.assoc,t,Iso.trans_hom,Category.assoc]⟩

theorem Carries.tensor {X' Y' : C} {F : Frame X} {H : Frame Y} {K : Frame X'} {L : Frame Y'}
    {a : X ⟶ Y} {b : X' ⟶ Y'} (ha : F.Carries H a) (hb : K.Carries L b) :
    (F.tensor pt K).Carries (H.tensor pt L) (a ⊗ₘ b) := by
  intro p
  obtain ⟨j,e,h⟩ := ha p.1
  obtain ⟨k,d,t⟩ := hb p.2
  refine ⟨(j,k),e ⊗ᵢ d,?_⟩
  change (F.inc p.1 ⊗ₘ K.inc p.2) ≫ _ = (e.hom ⊗ₘ d.hom) ≫ (H.inc j ⊗ₘ L.inc k)
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,t]

theorem associate (F : Frame X) (H : Frame Y) (K : Frame Z) :
    ((F.tensor pt H).tensor pt K).Carries (F.tensor pt (H.tensor pt K)) (α_ X Y Z).hom :=
  fun ⟨⟨i,j⟩,k⟩ => ⟨(i,j,k),α_ _ _ _,associator_naturality (F.inc i) (H.inc j) (K.inc k)⟩

theorem unassociate (F : Frame X) (H : Frame Y) (K : Frame Z) :
    (F.tensor pt (H.tensor pt K)).Carries ((F.tensor pt H).tensor pt K) (α_ X Y Z).inv :=
  fun ⟨i,j,k⟩ => ⟨((i,j),k),α_ _ _ _ |>.symm,
    associator_inv_naturality (F.inc i) (H.inc j) (K.inc k)⟩

open Boundary

variable {G : Type} [Group G] (T : G →* Aut Y)

/-- The action by postcomposition, allowing any source. -/
def post (A : C) : Representation ℂ G (A ⟶ Y) where
  toFun g := Linear.rightComp ℂ A (T g).asIso.hom
  map_one' := by ext f; change f ≫ (T 1).asIso.hom = f; rw [map_one]; exact Category.comp_id _
  map_mul' g h := by
    ext f
    change f ≫ (T (g * h)).asIso.hom = (f ≫ (T h).asIso.hom) ≫ (T g).asIso.hom
    rw [map_mul,Category.assoc]; rfl

/-- For fixed input and output summands, Schur's lemma makes the line of
matrix units independent of the chosen isomorphism. -/
def lines (F : Frame Y) : Set (Submodule ℂ (Y ⟶ Y)) :=
  {P | ∃ i j, ∃ e : F.obj i ≅ F.obj j,
    P = Submodule.span ℂ {F.proj i ≫ e.hom ≫ F.inc j}}

theorem lines_finite (F : Frame Y) : F.lines.Finite := by
  let B := {p : F.I × F.I // Nonempty (F.obj p.1 ≅ F.obj p.2)}
  let L (p : B) := Submodule.span ℂ
    {F.proj p.val.1 ≫ p.property.some.hom ≫ F.inc p.val.2}
  apply (Set.finite_range L).subset
  rintro P ⟨i,j,e,rfl⟩
  let p : B := ⟨(i,j),⟨e⟩⟩
  refine ⟨p,Submodule.span_singleton_eq_span_singleton.mpr ?_⟩
  obtain ⟨r,h⟩ := exists_unit_smul_iso (split_of_isAlgClosed C ℂ (F.obj i)) e p.property.some
  exact ⟨r,by rw [h,Linear.smul_comp,Linear.comp_smul]; rfl⟩

/-- In the kernel of the permutation action, each term of the resolution
of the identity is an eigenvector. Precomposition gives the same result
on every multiplicity space. -/
theorem split (F : Frame Y) (S : Set G) (gen : Subgroup.closure S = ⊤)
    (pos : ∀ g ∈ S, F.Carries F (T g).asIso.hom) (A : C) :
    (post T A).IsSemisimpleRepresentation := by
  have stable : ∀ g ∈ S, ∀ P ∈ F.lines, P.map (post T Y g) ∈ F.lines := by
    rintro g hg P ⟨i,j,e,rfl⟩
    obtain ⟨k,d,hd⟩ := pos g hg j
    refine ⟨i,k,e ≪≫ d,?_⟩
    rw [Submodule.map_span,Set.image_singleton]
    change Submodule.span ℂ {(F.proj i ≫ e.hom ≫ F.inc j) ≫ (T g).asIso.hom} = _
    rw [Category.assoc,Category.assoc,hd,Iso.trans_hom,Category.assoc]
  let := F.lines_finite.to_subtype
  obtain ⟨q,hq⟩ := finite_permutation (post T Y) S gen F.lines F.lines_finite stable
  refine finite_semisimple q q.ker.subtype (fun x hx => ⟨⟨x,hx⟩,rfl⟩) ?_
  apply eigen_span
  intro W hw
  apply top_unique
  intro f _
  have eq : ∑ i, f ≫ (F.proj i ≫ F.inc i) = f := by
    rw [← Preadditive.comp_sum,F.total,Category.comp_id]
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  apply hw
  intro g
  let u := F.proj i ≫ F.inc i
  have hu : Submodule.span ℂ {u} ∈ F.lines := ⟨i,i,Iso.refl _,by simp [u]⟩
  have line := hq g.val g.property _ hu
  have mem : post T Y g.val u ∈ Submodule.span ℂ {u} :=
    line ▸ (show post T Y g.val u ∈ (Submodule.span ℂ {u}).map (post T Y g.val) from
      ⟨u,Submodule.mem_span_singleton_self _,rfl⟩)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨c,?_⟩
  change c • (f ≫ u) = (f ≫ u) ≫ (T g.val).asIso.hom
  rw [← Linear.comp_smul,hc,Category.assoc]; rfl

end Frame
end CatLib.Frobenius.Disk
