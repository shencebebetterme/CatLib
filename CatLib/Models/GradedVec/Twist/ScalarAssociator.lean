module

public import CatLib.CategoryTheory.Monoidal.ComparisonConstraints
public import CatLib.Models.GradedVec.Twist.GaugeConverse
public import CatLib.Models.GradedVec.LineVectors

/-! # The scalar associator of a graded tensor presentation

The two ways to compare a triple of homogeneous lines differ by a unit ω(a,b,c).
The pentagon of the induced associator gives the three-cocycle condition.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory

/-- For End(X) = k any two isomorphisms X ≅ Y differ by a unit scalar. -/
theorem exists_unit_smul_iso {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {X Y : C} (h : Function.Bijective (algebraMap k (End X))) (p q : X ≅ Y) :
    ∃ r : kˣ, p.hom = (r : k) • q.hom := by
  obtain ⟨r, hr⟩ := exists_unit_smul_id h (p ≪≫ q.symm)
  exact ⟨r, by simpa [Linear.smul_comp] using congrArg (· ≫ q.hom) hr⟩

namespace GradedVec
universe u
variable {k G : Type u} [Field k] [Group G]
local notation "V" => GradedVec k G
variable {C : Type*} [Category* C] [MonoidalCategory C] (F : GradedVec k G ⥤ C) [F.Full] [F.Faithful]
  (ε : 𝟙_ C ≅ F.obj (𝟙_ (GradedVec k G))) (μ : curriedTensorPre F ≅ curriedTensorPost F)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "L" => line k
local notation "A" => TensorComparison.associator F μ

/-- On k_a,k_b,k_c the transported associator is a scalar multiple of the standard associator. -/
theorem exists_associatorScalar (a b c : G) :
    ∃ r : kˣ, (A (L a) (L b) (L c)).hom = (r : k) • (α_ (L a) (L b) (L c)).hom := by
  let q := (lineTensorIso k a b ⊗ᵢ Iso.refl (L c)) ≪≫ lineTensorIso k (a*b) c
  exact exists_unit_smul_iso (bijective_algebraMap_end_of_iso q.symm (line_scalars k _)) _ _

/-- The scalar ω(a,b,c) of the transported associator on a triple of homogeneous lines. -/
def associatorScalar (a b c : G) : kˣ := (exists_associatorScalar F μ a b c).choose

theorem associatorScalar_spec (a b c : G) :
    (A (L a) (L b) (L c)).hom = (associatorScalar F μ a b c : k) • (α_ (L a) (L b) (L c)).hom :=
  (exists_associatorScalar F μ a b c).choose_spec

include ε in
/-- The same scalar acts on every triple isomorphic to these lines. -/
theorem associatorScalar_of_iso {X Y Z : V} {a b c : G} (f : X ≅ L a) (g : Y ≅ L b) (h : Z ≅ L c) :
    (A X Y Z).hom = (associatorScalar F μ a b c : k) • (α_ X Y Z).hom := by
  apply (cancel_mono (f ⊗ᵢ (g ⊗ᵢ h)).hom).mp
  change _ ≫ (f.hom ⊗ₘ (g.hom ⊗ₘ h.hom)) = _ ≫ _
  rw [← TensorComparison.associator_naturality F ε μ, associatorScalar_spec, Linear.comp_smul,
    MonoidalCategory.associator_naturality, Linear.smul_comp]
  rfl

include ε in
/-- The two composites around the pentagon give precisely δω = 1. -/
theorem associatorScalar_isCocycle : IsAssociatorCocycle (associatorScalar F μ) := by
  intro a b c d
  let w := associatorScalar F μ
  have eq := TensorComparison.pentagon F ε μ (L a) (L b) (L c) (L d)
  rw [associatorScalar_spec, associatorScalar_spec,
    associatorScalar_of_iso F ε μ (Iso.refl _) (lineTensorIso k b c) (Iso.refl _),
    associatorScalar_of_iso F ε μ (lineTensorIso k a b) (Iso.refl _) (Iso.refl _),
    associatorScalar_of_iso F ε μ (Iso.refl _) (Iso.refl _) (lineTensorIso k c d)] at eq
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, MonoidalCategory.pentagon] at eq
  let p := (α_ (L a ⊗ L b) (L c) (L d)) ≪≫ (α_ (L a) (L b) (L c ⊗ L d))
  let q := (((lineTensorIso k a b ⊗ᵢ Iso.refl (L c)) ≪≫ lineTensorIso k (a*b) c) ⊗ᵢ Iso.refl (L d)) ≪≫
    lineTensorIso k (a*b*c) d
  let : Simple (((L a ⊗ L b) ⊗ L c) ⊗ L d) := Simple.of_iso q
  have hn : p.hom ≠ 0 := fun h => Simple.not_isZero _ (Limits.IsZero.of_mono_eq_zero _ h)
  apply Units.ext
  apply smul_left_injective k hn
  simpa only [p, Iso.trans_hom, Units.val_mul, mul_comm, mul_assoc, mul_left_comm] using eq.symm

/-- Arrows out of a triple convolution agree if all their restrictions to triples of lines agree. -/
theorem tripleHom_ext_lines {X Y Z T : V} {p q : (X ⊗ Y) ⊗ Z ⟶ T}
    (h : ∀ (a b c : G) (f : L a ⟶ X) (g : L b ⟶ Y) (i : L c ⟶ Z),
      ((f ⊗ₘ g) ⊗ₘ i) ≫ p = ((f ⊗ₘ g) ⊗ₘ i) ≫ q) : p = q := by
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply leftTriple_ext
  intro a b c x y z
  let v := pureTensor ((L a).obj ⊗ (L b).obj) (L c).obj rfl
    (pureTensor (L a).obj (L b).obj rfl (lineVector a) (lineVector b)) (lineVector c)
  have eq := congrArg (fun t : ((L a ⊗ L b) ⊗ L c) ⟶ T => t.hom.app ⟨a*b*c⟩ v)
    (h a b c (fromLine x) (fromLine y) (fromLine z))
  change p.hom.app _ (((((fromLine x).hom ⊗ₘ (fromLine y).hom) ⊗ₘ (fromLine z).hom).app _) v) =
    q.hom.app _ (((((fromLine x).hom ⊗ₘ (fromLine y).hom) ⊗ₘ (fromLine z).hom).app _) v) at eq
  simpa only [v, tensorHom_pureTensor, fromLine_vector] using eq

/-- The finite graded-space associator with scalar w, as an isomorphism between ordinary convolutions. -/
def finiteTwistAssociator (w : G → G → G → kˣ) (X Y Z : V) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  ObjectProperty.isoMk (IsFinite k G) (twistAssociator w X.obj Y.obj Z.obj)

include ε in
/-- On all graded spaces the associator induced by F and μ is the cocycle twist α^ω. -/
theorem associator_eq_twist (X Y Z : V) :
    (A X Y Z).hom = (finiteTwistAssociator (associatorScalar F μ) X Y Z).hom := by
  apply tripleHom_ext_lines
  intro a b c f g h
  let w := associatorScalar F μ
  have naturality :
      ((f ⊗ₘ g) ⊗ₘ h) ≫ (finiteTwistAssociator w X Y Z).hom =
        (finiteTwistAssociator w (L a) (L b) (L c)).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
    (twistedMonoidal k G w (associatorScalar_isCocycle F ε μ)).associator_naturality f g h
  rw [TensorComparison.associator_naturality F ε μ, naturality, associatorScalar_spec]
  exact congrArg (· ≫ (f ⊗ₘ (g ⊗ₘ h))) (TwistedGradedVec.lineAssociator_hom (ω := w) a b c).symm

end GradedVec
end CatLib
