module

public import CatLib.FusionCategory.Frobenius.ReversePivot

/-! # Transporting two-sided pairings through a tensor functor

For a monoidal functor out of a product of pivotal categories, the
comparisons on the images are natural and tensor-compatible.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PivotalTransport
open CategoryTheory MonoidalCategory FusionCenter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {X Y : C} {A B : D}

def push (F : C ⥤ E) [F.Monoidal] (P : Pairings X) : Pairings (F.obj X) where
  dual := F.obj P.dual
  forward := letI := P.forward; mapExactPairing F _ _
  backward := letI := P.backward; mapExactPairing F _ _

variable (F : C ⥤ E) [F.Monoidal]

private theorem push_fwd (P : Pairings X) :
    (push F P).forward.evaluation' =
      μ F P.dual X ≫ F.map P.forward.evaluation' ≫ Functor.OplaxMonoidal.η F := rfl

private theorem push_bwd (P : Pairings X) :
    (push F P).backward.evaluation' =
      μ F X P.dual ≫ F.map P.backward.evaluation' ≫ Functor.OplaxMonoidal.η F := rfl

theorem push_natural [RightRigidCategory E] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (g : Q.dual ⟶ P.dual) (h : Compatible P Q f g) :
    F.map f ≫ (push F Q).liftIso.hom =
      (push F P).liftIso.hom ≫ (doubleDual E).map (F.map f) := by
  apply (compatible_iff _ _ _).mp
  refine ⟨F.map g, ?_, ?_⟩
  · rw [push_fwd, push_fwd]
    change _ ≫ _ = F.obj Q.dual ◁ F.map f ≫ _
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      h.forward]
  · rw [push_bwd, push_bwd]
    change F.map f ▷ F.obj Q.dual ≫ _ = _
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      h.backward]

private def close (P : Pairings X) (Y : C) : P.dual ⊗ X ⊗ Y ⟶ Y :=
  (α_ P.dual X Y).inv ≫ P.forward.evaluation' ▷ Y ≫ (λ_ Y).hom

private theorem close_map (P : Pairings X) (Y : C) :
    F.obj P.dual ◁ μ F X Y ≫ μ F P.dual (X ⊗ Y) ≫ F.map (close P Y) =
      close (push F P) (F.obj Y) := by
  unfold close
  rw [push_fwd]
  simp only [F.map_comp, associativity_inv_assoc, comp_whiskerRight, Category.assoc,
    left_unitality F, whiskerRight_η_ε_assoc, μ_natural_left_assoc]
  rfl

private theorem cap (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).forward.evaluation' =
      (α_ Q.dual P.dual (X ⊗ Y)).hom ≫ Q.dual ◁ close P Y ≫ Q.forward.evaluation' := by
  simp only [close, tensor_cap, whiskerLeft_comp, Category.assoc]

private theorem push_tensor_cap (P : Pairings X) (Q : Pairings Y) :
    μ F Q.dual P.dual ▷ (F.obj X ⊗ F.obj Y) ≫ F.obj (Q.dual ⊗ P.dual) ◁ μ F X Y ≫
      (push F (P.tensor Q)).forward.evaluation' =
      ((push F P).tensor (push F Q)).forward.evaluation' := by
  rw [cap, ← close_map]
  change _ ≫ _ ≫ μ F (Q.dual ⊗ P.dual) (X ⊗ Y) ≫
      F.map (P.tensor Q).forward.evaluation' ≫ Functor.OplaxMonoidal.η F =
    (α_ (F.obj Q.dual) (F.obj P.dual) (F.obj X ⊗ F.obj Y)).hom ≫
    F.obj Q.dual ◁ _ ≫ μ F Q.dual Y ≫ F.map Q.forward.evaluation' ≫ _
  rw [cap, F.map_comp, F.map_comp, Category.assoc (F.map _), ← whisker_exchange_assoc, associativity_assoc,
    associator_naturality_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]

theorem push_tensor [RightRigidCategory E] (P : Pairings X) (Q : Pairings Y) :
    μ F X Y ≫ (push F (P.tensor Q)).liftIso.hom =
      ((push F P).liftIso.hom ⊗ₘ (push F Q).liftIso.hom) ≫
      (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫ (doubleDual E).map (μ F X Y) := by
  have h : Compatible ((push F P).tensor (push F Q)) (push F (P.tensor Q))
      (μ F X Y) (Functor.OplaxMonoidal.δ F Q.dual P.dual) := by
    constructor
    · rw [← push_tensor_cap, whiskerRight_δ_μ_assoc]
      rfl
    · have e := push_tensor_cap F Q.swap P.swap
      change μ F X Y ▷ _ ≫ (F.obj (X ⊗ Y)) ◁ μ F Q.dual P.dual ≫ _ = _ at e
      rw [← whisker_exchange_assoc] at e
      change μ F X Y ▷ _ ≫ _ =
        (F.obj X ⊗ F.obj Y) ◁ Functor.OplaxMonoidal.δ F Q.dual P.dual ≫
        ((push F Q.swap).tensor (push F P.swap)).forward.evaluation'
      rw [← e, whiskerLeft_δ_μ_assoc]
  have h' := (compatible_iff _ _ _).mp ⟨_, h⟩
  rw [Pairings.liftIso_tensor, Iso.trans_hom, Category.assoc] at h'
  exact h'

@[instance_reducible] def pairCap {X' : C} {A' : D} (t : ExactPairing X X') (u : ExactPairing A A') :
    ExactPairing (X, A) (X', A') where
  coevaluation' := t.coevaluation' ×ₘ u.coevaluation'
  evaluation' := t.evaluation' ×ₘ u.evaluation'
  coevaluation_evaluation' := Prod.ext t.coevaluation_evaluation' u.coevaluation_evaluation'
  evaluation_coevaluation' := Prod.ext t.evaluation_coevaluation' u.evaluation_coevaluation'

def pair (P : Pairings X) (R : Pairings A) : Pairings (X, A) where
  dual := (P.dual, R.dual)
  forward := pairCap P.forward R.forward
  backward := pairCap P.backward R.backward

theorem compatible_pair {P : Pairings X} {Q : Pairings Y} {R : Pairings A} {S : Pairings B}
    {f : X ⟶ Y} {g : Q.dual ⟶ P.dual} {a : A ⟶ B} {b : S.dual ⟶ R.dual}
    (h : Compatible P Q f g) (i : Compatible R S a b) :
    Compatible (pair P R) (pair Q S) (f ×ₘ a) (g ×ₘ b) :=
  ⟨Prod.ext h.forward i.forward, Prod.ext h.backward i.backward⟩

theorem compatible_pair_tensor (P : Pairings X) (Q : Pairings Y) (R : Pairings A)
    (S : Pairings B) :
    Compatible ((pair P R).tensor (pair Q S)) (pair (P.tensor Q) (R.tensor S)) (𝟙 _) (𝟙 _) := by
  constructor <;> simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]

variable [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E]
    (J : C × D ⥤ E) [J.Monoidal] (p : PivotalStructure C) (q : PivotalStructure D)

/-- The comparison on an exterior pair. -/
def exteriorComparison (Z : C × D) : J.obj Z ≅ (doubleDual E).obj (J.obj Z) :=
  (push J (pair (paired p Z.1) (paired q Z.2))).liftIso

theorem exteriorComparison_natural {Z Z' : C × D} (f : Z ⟶ Z') :
    J.map f ≫ (exteriorComparison J p q Z').hom =
      (exteriorComparison J p q Z).hom ≫ (doubleDual E).map (J.map f) := by
  obtain ⟨g, hg⟩ := (compatible_iff _ _ _).mpr (paired_natural p f.1)
  obtain ⟨b, hb⟩ := (compatible_iff _ _ _).mpr (paired_natural q f.2)
  exact push_natural J _ _ _ _ (compatible_pair hg hb)

theorem exteriorComparison_tensor (Z W : C × D) :
    μ J Z W ≫ (exteriorComparison J p q (Z ⊗ W)).hom =
      ((exteriorComparison J p q Z).hom ⊗ₘ (exteriorComparison J p q W).hom) ≫
      (doubleDualTensor (J.obj Z) (J.obj W)).hom ≫ (doubleDual E).map (μ J Z W) := by
  obtain ⟨g, hg⟩ := (compatible_iff _ _ _).mpr (paired_tensor p Z.1 W.1)
  obtain ⟨b, hb⟩ := (compatible_iff _ _ _).mpr (paired_tensor q Z.2 W.2)
  have h := push_natural J _ _ _ _ (compatible_pair hg hb)
  have e := push_natural J _ _ _ _ (compatible_pair_tensor (paired p Z.1) (paired p W.1)
    (paired q Z.2) (paired q W.2))
  change J.map (𝟙 (Z ⊗ W)) ≫ _ = _ ≫ (doubleDual E).map (J.map (𝟙 (Z ⊗ W))) at h
  rw [J.map_id, Category.id_comp, (doubleDual E).map_id, Category.comp_id] at h e
  change _ ≫ (push J (pair (paired p (Z.1 ⊗ W.1)) (paired q (Z.2 ⊗ W.2)))).liftIso.hom = _
  rw [← h, e]
  exact push_tensor J _ _

end CatLib.Frobenius.PivotalTransport
