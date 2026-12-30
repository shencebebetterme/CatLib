/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:13:26 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.ChannelBasis
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided recognition by multiplicity-free recoupling and crossing coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.ChannelComparison.Basis
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Category BraidedCategory Labels

variable {k I : Type} [Field k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D]
    {V : I → C} {W : I → D}

variable [Fintype I] {N : I → I → I → Bool}
    (P : Basis N V) (Q : Basis N W)
    (F : C ⥤ D) [F.Additive] (e : ∀ i, W i ≅ F.obj (V i))

/-- Expand a right-associated tree in left-associated trees. -/
def Recouples (A : I → I → I → I → I → I → k) : Prop :=
  ∀ i j l b a, P.inc i a b ≫ V i ◁ P.inc j l a ≫ (α_ _ _ _).inv =
    ∑ c, A i j l b a c • (P.inc c l b ≫ P.inc i j c ▷ V l)

def Crosses [BraidedCategory C] (R : I → I → I → k) : Prop :=
  ∀ i j a, P.inc i j a ≫ (β_ _ _).hom = R i j a • P.inc j i a

section
variable (μ : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun X Y => Iso.app (Iso.app μ X) Y
variable (h : ∀ i j a, Q.inc i j a ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ ((μ.app (V i)).app (V j)).hom =
    (e a).hom ≫ F.map (P.inc i j a))
include h

omit [F.Additive] in
@[reassoc] theorem right_tree (i j l b a : I) :
    Q.inc i a b ≫ W i ◁ Q.inc j l a ≫ ((e i).hom ⊗ₘ ((e j).hom ⊗ₘ (e l).hom)) ≫
      F.obj (V i) ◁ (m (V j) (V l)).hom ≫ (m (V i) (V j ⊗ V l)).hom =
    (e b).hom ≫ F.map (P.inc i a b ≫ V i ◁ P.inc j l a) := by
  rw [whiskerLeft_comp_tensorHom_assoc,tensorHom_comp_whiskerLeft_assoc,assoc,h,
    ← tensorHom_comp_whiskerLeft_assoc,TensorComparison.natR,reassoc_of% h,F.map_comp]

omit [F.Additive] in
theorem left_tree (i j l b c : I) :
    Q.inc c l b ≫ Q.inc i j c ▷ W l ≫ (((e i).hom ⊗ₘ (e j).hom) ⊗ₘ (e l).hom) ≫
      (m (V i) (V j)).hom ▷ F.obj (V l) ≫ (m (V i ⊗ V j) (V l)).hom =
    (e b).hom ≫ F.map (P.inc c l b ≫ P.inc i j c ▷ V l) := by
  rw [whiskerRight_comp_tensorHom_assoc,tensorHom_comp_whiskerRight_assoc,assoc,h,
    ← tensorHom_comp_whiskerRight_assoc,TensorComparison.natL,reassoc_of% h,F.map_comp]

variable [F.Linear k]
theorem associate {A : I → I → I → I → I → I → k}
    (p : P.Recouples A) (q : Q.Recouples A) (i j l : I) :
    F.obj (V i) ◁ (m (V j) (V l)).hom ≫ (m (V i) (V j ⊗ V l)).hom ≫ F.map (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫ (m (V i) (V j)).hom ▷ F.obj (V l) ≫ (m (V i ⊗ V j) (V l)).hom := by
  apply (cancel_epi ((e i).hom ⊗ₘ ((e j).hom ⊗ₘ (e l).hom))).mp
  apply Q.right_ext i j l
  intro a b
  rw [right_tree_assoc P Q F e μ h,← F.map_comp,assoc,p i j l b a,
    associator_inv_naturality_assoc,reassoc_of% (q i j l b a)]
  simp only [F.map_sum,Functor.map_smul,Preadditive.comp_sum,Linear.comp_smul,
    Preadditive.sum_comp,Linear.smul_comp,assoc,left_tree P Q F e μ h]

variable [BraidedCategory C] [BraidedCategory D]

omit [F.Additive] in
theorem braid {R : I → I → I → k} (p : P.Crosses R) (q : Q.Crosses R) (i j : I) :
    (m (V i) (V j)).hom ≫ F.map (β_ _ _).hom = (β_ _ _).hom ≫ (m (V j) (V i)).hom := by
  apply (cancel_epi ((e i).hom ⊗ₘ (e j).hom)).mp
  apply Q.ext i j
  intro a
  rw [reassoc_of% h,← F.map_comp,p i j a,
    braiding_naturality_assoc,← assoc,q i j a,Linear.smul_comp,h,Functor.map_smul,Linear.comp_smul]
end

/-- Equality of numerical F and R symbols in some trivalent bases gives
a linear braided equivalence. Unit compatibility follows from associativity. -/
theorem recognition [IsAlgClosed k] [BraidedCategory C] [BraidedCategory D]
    (v : Labels V) (w : Labels W) (u : I) (s : V u ≅ 𝟙_ C) (t : W u ≅ 𝟙_ D)
    {A : I → I → I → I → I → I → k} {R : I → I → I → k}
    (p : P.Recouples A) (q : Q.Recouples A) (r : P.Crosses R) (z : Q.Crosses R) :
    Nonempty (LinearBraidedEquivalence k C D) := by
  obtain ⟨E,lin,⟨f⟩⟩ := v.equivalence (k := k) w
  let F := E.functor
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let : F.Linear k := lin
  obtain ⟨η,b⟩ := P.tensorator Q F f v
  let c := coreMonoidalOfAssociativity F (t.symm ≪≫ f u ≪≫ F.mapIso s)
    (fun X Y => (η.app X).app Y) (TensorComparison.natural F η)
    (v.association F η (P.associate Q F f η b p q))
  let : F.Braided := { c.toMonoidal with braided := v.crossing F η (P.braid Q F f η b r z) }
  exact ⟨{ equiv := E, braided := inferInstanceAs F.Braided, additive := inferInstanceAs F.Additive, linear := lin }⟩

end CatLib.ChannelComparison.Basis
