/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The action comparison convention follows quantum-topology 4934c65,
TensorCat/Picard/LiftedExtension.lean. The tests and reconstruction
use CatLib homogeneous cancellation.
-/
module

public import CatLib.TensorCategory.Crossed.CoefficientExtraction
public import CatLib.FusionCategory.BraidedAutAction
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Comparing a crossed extension with a braided group action

For a monoidal marking into a crossed extension, a lift identifies
translation of the marking with the prescribed action. It can be tested
on homogeneous objects by crossings satisfying the two hexagons and
right linearity on the neutral component.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction BraidedAut
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [BraidedFusionCategory k C]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)] [CategoricalGroupAction G D]
    [TensorGroupAction k G D] {γ : FusionGrading k D G}
    (B : CrossedBraiding γ) (F : C ⥤ D) [F.Monoidal] (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal]
local notation "T" a:max => act D a
local notation "A" a:max => Functor.obj (BraidedAut.action L) (Discrete.mk a)
local notation "M" a:max b:max => actionMul L (Discrete.mk a) (Discrete.mk b)

/-- An identification of tensor actions along the marking. -/
structure LiftComparison where
  iso (g : G) : F ⋙ (T g) ≅ (A g) ⋙ F
  monoidal (g : G) : (iso g).hom.IsMonoidal
  product (g h : G) (X : C) :
    (mulIso D g h).hom.app (F.obj X) ≫ (iso (g*h)).hom.app X =
      (T g).map ((iso h).hom.app X) ≫ (iso g).hom.app ((A h).obj X) ≫ F.map ((M g h).hom.app X)

/-- Tests on the given homogeneous objects. Right linearity only involves
the neutral braiding, not the specified group action. -/
structure LiftCrossing where
  iso {g : G} {m : D} (hm : γ.component k D g m) (X : C) : m ⊗ F.obj X ≅ F.obj ((A g).obj X) ⊗ m
  natural {g : G} {m n : D} (hm : γ.component k D g m) (hn : γ.component k D g n) (f : m ⟶ n)
      (X : C) : f ▷ F.obj X ≫ (iso hn X).hom = (iso hm X).hom ≫ F.obj ((A g).obj X) ◁ f
  charge {g : G} {m : D} (hm : γ.component k D g m) {X Y : C} (f : X ⟶ Y) :
    m ◁ F.map f ≫ (iso hm Y).hom = (iso hm X).hom ≫ F.map ((A g).map f) ▷ m
  right {g : G} {m n : D} (hm : γ.component k D g m) (hn : γ.component k D 1 n)
      (p : γ.component k D g (m ⊗ n)) (X : C) :
    m ◁ (B.neutralIso hn (F.obj X)).hom ≫ (α_ m (F.obj X) n).inv ≫ (iso hm X).hom ▷ n ≫
        (α_ (F.obj ((A g).obj X)) m n).hom =
      (α_ m n (F.obj X)).inv ≫ (iso p X).hom
  tensor {g : G} {m : D} (hm : γ.component k D g m) (X Y : C) :
    (α_ m (F.obj X) (F.obj Y)).hom ≫ m ◁ μ F X Y ≫ (iso hm (X ⊗ Y)).hom =
      (iso hm X).hom ▷ F.obj Y ≫ (α_ (F.obj ((A g).obj X)) m (F.obj Y)).hom ≫
        F.obj ((A g).obj X) ◁ (iso hm Y).hom ≫
        (α_ (F.obj ((A g).obj X)) (F.obj ((A g).obj Y)) m).inv ≫ μ ((A g) ⋙ F) X Y ▷ m
  product {g h : G} {m n : D} (hm : γ.component k D g m) (hn : γ.component k D h n) (X : C) :
    (α_ m n (F.obj X)).inv ≫ (iso (γ.tensor_support hm hn) X).hom =
      m ◁ (iso hn X).hom ≫ (α_ m (F.obj ((A h).obj X)) n).inv ≫
        (iso hm ((A h).obj X)).hom ▷ n ≫ (α_ (F.obj ((A g).obj ((A h).obj X))) m n).hom ≫
          F.map ((M g h).hom.app X) ▷ (m ⊗ n)

variable {B F L}

namespace LiftCrossing
variable (w : B.LiftCrossing F L) (hf : γ.IsFaithful)
include hf

theorem comparison (g : G) (X : C) :
    ∃! i : (T g).obj (F.obj X) ≅ F.obj ((A g).obj X),
      ∀ m (hm : γ.component k D g m), B.withMap hm i.hom = (w.iso hm X).hom :=
  B.existsUnique_withMap hf g (fun _ hm => w.iso hm X)
    (fun hm hn f => w.natural hm hn f X) (fun _ _ hm hn p => w.right hm hn p X)

def comparisonIso (g : G) : F ⋙ (T g) ≅ (A g) ⋙ F :=
  NatIso.ofComponents (fun X => (w.comparison hf g X).choose) (by
    intro X Y f
    apply B.withMap_ext hf
    intro m hm
    change B.withMap hm ((T g).map (F.map f) ≫ _) = B.withMap hm (_ ≫ F.map ((A g).map f))
    rw [← B.withMap_right,← B.withMap_comp,(w.comparison hf g X).choose_spec.1,
      (w.comparison hf g Y).choose_spec.1,w.charge])

theorem comparisonIso_app (g : G) (X : C) {m : D} (hm : γ.component k D g m) :
    B.withMap hm ((w.comparisonIso hf g).hom.app X) = (w.iso hm X).hom :=
  (w.comparison hf g X).choose_spec.1 m hm

theorem comparison_monoidal (g : G) : (w.comparisonIso hf g).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  let i := (w.comparisonIso hf g).hom
  apply (cancel_epi (δ (T g) (F.obj X) (F.obj Y))).mp
  rw [comp_μ F (T g),Category.assoc,δ_μ_assoc]
  apply B.withMap_ext hf
  intro m hm
  apply (cancel_epi (α_ m (F.obj X) (F.obj Y)).hom).mp
  erw [← B.withMap_right,w.comparisonIso_app hf g (X ⊗ Y),w.tensor hm,
    ← w.comparisonIso_app hf g X,← w.comparisonIso_app hf g Y,
    reassoc_of% B.withMap_tensor hm (i.app X) (i.app Y),B.withMap_comp,Category.assoc]

omit hf w [CategoricalGroupAction G D] [TensorGroupAction k G D] in
theorem cancel_product {U V : D} (hγ : γ.IsFaithful) (g h : G) {u v : U ⟶ V}
    (e : ∀ m n, γ.component k D g m → γ.component k D h n → u ▷ (m ⊗ n) = v ▷ (m ⊗ n)) :
    u = v := by
  apply γ.cancel_component hγ g
  intro m hm
  apply γ.cancel_component hγ h
  intro n hn
  apply (cancel_mono (α_ V m n).hom).mp
  rw [associator_naturality_left,associator_naturality_left,e m n hm hn]

theorem comparison_product (g h : G) (X : C) :
    (mulIso D g h).hom.app (F.obj X) ≫ (w.comparisonIso hf (g*h)).hom.app X =
      (T g).map ((w.comparisonIso hf h).hom.app X) ≫
        (w.comparisonIso hf g).hom.app ((A h).obj X) ≫ F.map ((M g h).hom.app X) := by
  apply (cancel_epi ((mulIso D g h).inv.app (F.obj X))).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply cancel_product hf g h
  intro m n hm hn
  let p := γ.tensor_support hm hn
  apply (cancel_epi (B.cross p (F.obj X)).hom).mp
  apply (cancel_epi (α_ m n (F.obj X)).inv).mp
  let i := (w.comparisonIso hf h).hom.app X
  let r := (w.comparisonIso hf g).hom.app ((A h).obj X)
  change (α_ m n (F.obj X)).inv ≫ B.withMap p _ =
    (α_ m n (F.obj X)).inv ≫ B.withMap p _
  erw [w.comparisonIso_app hf (g*h) X,w.product hm hn,← w.comparisonIso_app hf h X hn,
    ← w.comparisonIso_app hf g ((A h).obj X) hm,reassoc_of% B.withMap_product hm hn i r,
    B.withMap_comp,Category.assoc,Category.assoc]

/-- The action comparison reconstructed from the homogeneous crossings. -/
def toComparison : LiftComparison F L where
  iso := w.comparisonIso hf
  monoidal := w.comparison_monoidal hf
  product := w.comparison_product hf

end LiftCrossing
end CatLib.CrossedBraiding
