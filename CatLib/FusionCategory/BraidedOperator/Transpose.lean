/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:07:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.TensorMates
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.Basic

/-! # Transposition on three self-dual strands

The braid reversing the order of three strands carries the contravariant
transpose of either adjacent channel to the same adjacent pair. This
fixes every self-dual multiplicity-one projection on both pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory BraidedCategory MonoidalLinear FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Transpose
variable {C : Type*} [Category* C]
section
variable [MonoidalCategory C] {X D : C} [ExactPairing X D]

/-- Use the specified pairing for both ends of an endomorphism. -/
def mate (D : C) {A : C} [ExactPairing A D] (f : A ⟶ A) : D ⟶ D :=
  @rightAdjointMate C _ _ A A ⟨D⟩ ⟨D⟩ f

theorem mate_comp (f g : X ⟶ X) : mate D (f ≫ g) = mate D g ≫ mate D f :=
  @comp_rightAdjointMate C _ _ X X X ⟨D⟩ ⟨D⟩ ⟨D⟩ f g

def transpose (e : D ≅ X) (f : X ⟶ X) : X ⟶ X :=
  e.inv ≫ mate D f ≫ e.hom

theorem transpose_comp (e : D ≅ X) (f g : X ⟶ X) :
    transpose e (f ≫ g) = transpose e g ≫ transpose e f := by
  simp only [transpose,mate_comp,Category.assoc,Iso.hom_inv_id_assoc]

theorem transpose_smul [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] (e : D ≅ X) (z : ℂ) (f : X ⟶ X) :
    transpose e (z • f) = z • transpose e f := by
  simp only [transpose,mate,rightAdjointMate,whiskerLeft_smul,smul_whiskerRight,
    Linear.smul_comp,Linear.comp_smul]

variable {A B Y : C} [ExactPairing A A] [ExactPairing B B] [ExactPairing Y Y]

private theorem mate_left (U : C) [ExactPairing U U] (f : X ⟶ X) :
    mate (D ⊗ U) (U ◁ f) = mate D f ▷ U := by
  have h := @tensorPairing_rightMate C _ _ U U X X ⟨U⟩ ⟨U⟩ ⟨D⟩ ⟨D⟩ (𝟙 U) f
  rw [@rightAdjointMate_id C _ _ U ⟨U⟩] at h
  simp only [id_tensorHom,tensorHom_id] at h
  exact h

private theorem mate_right (U : C) [ExactPairing U U] (f : X ⟶ X) :
    mate (U ⊗ D) (f ▷ U) = U ◁ mate D f := by
  have h := @tensorPairing_rightMate C _ _ X X U U ⟨D⟩ ⟨D⟩ ⟨U⟩ ⟨U⟩ f (𝟙 U)
  rw [@rightAdjointMate_id C _ _ U ⟨U⟩] at h
  simp only [id_tensorHom,tensorHom_id] at h
  exact h

private theorem mate_attach (f : A ⊗ B ⟶ A ⊗ B) :
    mate ((Y ⊗ B) ⊗ A) ((α_ A B Y).inv ≫ f ▷ Y ≫ (α_ A B Y).hom) =
      (α_ Y B A).hom ≫ Y ◁ mate (B ⊗ A) f ≫ (α_ Y B A).inv := by
  let p : HasRightDual ((A ⊗ B) ⊗ Y) := ⟨Y ⊗ (B ⊗ A)⟩
  let q : HasRightDual (A ⊗ B ⊗ Y) := ⟨(Y ⊗ B) ⊗ A⟩
  have ha : @rightAdjointMate C _ _ _ _ p q (α_ A B Y).hom = (α_ Y B A).hom :=
    exactPairing_mate_associator
  have hb : @rightAdjointMate C _ _ _ _ q p (α_ A B Y).inv = (α_ Y B A).inv := by
    apply (cancel_epi (α_ Y B A).hom).mp
    rw [Iso.hom_inv_id,← ha,← @comp_rightAdjointMate C _ _ _ _ _ q p q,
      Iso.inv_hom_id,@rightAdjointMate_id C _ _ _ q]
    rfl
  unfold mate
  rw [@comp_rightAdjointMate C _ _ _ _ _ q p q,
    @comp_rightAdjointMate C _ _ _ _ _ p p q,ha,hb,Category.assoc]
  exact congrArg (fun g => (α_ Y B A).hom ≫ g ≫ (α_ Y B A).inv) (mate_right Y f)

variable [BraidedCategory C]

/-- The positive braid reversing the order of three strands. -/
def turn (A B Y : C) : (Y ⊗ B) ⊗ A ≅ A ⊗ B ⊗ Y :=
  β_ (Y ⊗ B) A ≪≫ whiskerLeftIso A (β_ Y B)

private theorem turn_alt (A B Y : C) :
    turn A B Y = α_ Y B A ≪≫ whiskerLeftIso Y (β_ B A) ≪≫
      β_ Y (A ⊗ B) ≪≫ α_ A B Y := by
  apply Iso.ext
  simp only [turn,Iso.trans_hom,whiskerLeftIso_hom]
  rw [braiding_tensor_left_hom,braiding_tensor_right_hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem turn_right (A : C) [ExactPairing A A] (f : B ⊗ Y ⟶ B ⊗ Y) :
    transpose (turn A B Y) (A ◁ f) = A ◁ transpose (β_ Y B) f := by
  simp only [transpose,mate_left,turn,Iso.trans_hom,Iso.trans_inv,whiskerLeftIso_hom,
    whiskerLeftIso_inv,Category.assoc,braiding_naturality_left_assoc,Iso.inv_hom_id_assoc,
    whiskerLeft_comp]

theorem turn_left (Y : C) [ExactPairing Y Y] (f : A ⊗ B ⟶ A ⊗ B) :
    transpose (turn A B Y) ((α_ A B Y).inv ≫ f ▷ Y ≫ (α_ A B Y).hom) =
      (α_ A B Y).inv ≫ transpose (β_ B A) f ▷ Y ≫ (α_ A B Y).hom := by
  rw [turn_alt]
  simp only [transpose,mate_attach,Iso.trans_hom,Iso.trans_inv,whiskerLeftIso_hom,
    whiskerLeftIso_inv,Category.assoc,Iso.inv_hom_id_assoc,
    braiding_naturality_right_assoc,comp_whiskerRight]

end

variable [FusionCategory ℂ C]

/-- A multiplicity-one projection is independent of the splitting. -/
private theorem same_projection {A B : C} [Simple A] (p q : Retract A B)
    (one : Module.finrank ℂ (A ⟶ B) = 1) : q.r ≫ q.i = p.r ≫ p.i := by
  have ni : p.i ≠ 0 := fun z => id_nonzero A (by rw [← p.retract,z,Limits.zero_comp])
  have nr : p.r ≠ 0 := fun z => id_nonzero A (by rw [← p.retract,z,Limits.comp_zero])
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' p.i ni).mp one q.i
  obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_nonzero' p.r nr).mp
    ((simple_hom_finrank_swap ℂ A B).symm.trans one) q.r
  have ab := q.retract
  rw [← ha,← hb,Linear.smul_comp,Linear.comp_smul,p.retract,smul_smul] at ab
  have e := smul_left_injective ℂ (id_nonzero A) (ab.trans (one_smul ℂ _).symm)
  rw [← ha,← hb,Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm,e,one_smul]

theorem projection {A X D : C} [Simple A] [ExactPairing X D] (e : D ≅ X)
    (u : A ≅ (Aᘁ : C)) (p : Retract A X) (one : Module.finrank ℂ (A ⟶ X) = 1) :
    transpose e (p.r ≫ p.i) = p.r ≫ p.i := by
  let d : HasRightDual X := ⟨D⟩
  let a := RightRigidCategory.rightDual A
  let q : Retract A X := {
    i := u.hom ≫ @rightAdjointMate C _ _ X A d a p.r ≫ e.hom
    r := e.inv ≫ @rightAdjointMate C _ _ A X a d p.i ≫ u.inv
    retract := by
      simp only [Category.assoc,Iso.hom_inv_id_assoc]
      rw [← Category.assoc (@rightAdjointMate C _ _ X A d a p.r),
        ← @comp_rightAdjointMate C _ _ _ _ _ a d a, p.retract,
        @rightAdjointMate_id C _ _ _ a]
      simp }
  refine Eq.trans ?_ (same_projection p q one)
  unfold transpose mate
  dsimp only [q]
  rw [@comp_rightAdjointMate C _ _ _ _ _ d a d]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

/-- An endomorphism between copies of a simple summand is scalar. -/
theorem compressed {X A : C} [Simple A] (p : Retract A X) (f : X ⟶ X) :
    ∃ z : ℂ, (p.r ≫ p.i) ≫ f ≫ (p.r ≫ p.i) = z • (p.r ≫ p.i) := by
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id ℂ (p.i ≫ f ≫ p.r)
  refine ⟨z,?_⟩
  rw [Category.assoc,← Category.assoc f,← Category.assoc p.i,← hz]
  simp [Linear.comp_smul,Linear.smul_comp]

/-- Reversing a compressed word of fixed operators preserves its scalar. -/
theorem sandwich {X D : C} [ExactPairing X D] (e : D ≅ X) {E F P Q : X ⟶ X}
    (fixedE : transpose e E = E) (fixedF : transpose e F = F)
    (fixedP : transpose e P = P) (fixedQ : transpose e Q = Q)
    (scalar : ∃ z : ℂ, E ≫ (P ≫ F ≫ Q) ≫ E = z • E) :
    E ≫ P ≫ F ≫ Q ≫ E = E ≫ Q ≫ F ≫ P ≫ E := by
  obtain ⟨z,hz⟩ := scalar
  have t := congrArg (transpose e) hz
  simp only [transpose_comp,transpose_smul,fixedE,fixedF,fixedP,fixedQ,Category.assoc] at t
  simpa only [Category.assoc] using hz.trans t.symm

variable [BraidedCategory C] {U V Y A B I J : C}

/-- Restrict an operator to the first two tensor factors. -/
def onFirstPair (Y : C) (f : U ⊗ V ⟶ U ⊗ V) : U ⊗ V ⊗ Y ⟶ U ⊗ V ⊗ Y :=
  (α_ U V Y).inv ≫ f ▷ Y ≫ (α_ U V Y).hom

/-- Reversal symmetry for the overlap between two adjacent decompositions.
The left summand indexed by `A` must stay simple after tensoring by `Y`. -/
theorem triple_sandwich [Simple A] [Simple B] [Simple I] [Simple J] [Simple (A ⊗ Y)]
    (u : U ≅ (Uᘁ : C)) (v : V ≅ (Vᘁ : C)) (y : Y ≅ (Yᘁ : C))
    (a : A ≅ (Aᘁ : C)) (b : B ≅ (Bᘁ : C)) (i : I ≅ (Iᘁ : C)) (j : J ≅ (Jᘁ : C))
    (hA : Module.finrank ℂ (A ⟶ U ⊗ V) = 1) (hB : Module.finrank ℂ (B ⟶ U ⊗ V) = 1)
    (hI : Module.finrank ℂ (I ⟶ V ⊗ Y) = 1) (hJ : Module.finrank ℂ (J ⟶ V ⊗ Y) = 1)
    (s : Retract A (U ⊗ V)) (t : Retract B (U ⊗ V))
    (p : Retract I (V ⊗ Y)) (q : Retract J (V ⊗ Y)) :
    let E := onFirstPair Y (s.r ≫ s.i)
    let F := onFirstPair Y (t.r ≫ t.i)
    let P := U ◁ (p.r ≫ p.i)
    let Q := U ◁ (q.r ≫ q.i)
    E ≫ P ≫ F ≫ Q ≫ E = E ≫ Q ≫ F ≫ P ≫ E := by
  let : ExactPairing U U := exactPairingCongrRight u
  let : ExactPairing V V := exactPairingCongrRight v
  let : ExactPairing Y Y := exactPairingCongrRight y
  refine sandwich (turn U V Y) ?_ ?_ ?_ ?_ ?_
  · rw [onFirstPair,turn_left,projection (β_ V U) a s hA]
  · rw [onFirstPair,turn_left,projection (β_ V U) b t hB]
  · rw [turn_right,projection (β_ Y V) i p hI]
  · rw [turn_right,projection (β_ Y V) j q hJ]
  · let w : Retract (A ⊗ Y) (U ⊗ V ⊗ Y) := {
      i := s.i ▷ Y ≫ (α_ U V Y).hom
      r := (α_ U V Y).inv ≫ s.r ▷ Y
      retract := by simp [← comp_whiskerRight,s.retract] }
    have e : onFirstPair Y (s.r ≫ s.i) = w.r ≫ w.i := by
      simp only [onFirstPair,w,comp_whiskerRight,Category.assoc]
    rw [e]
    exact compressed w _

end Transpose
end CatLib.BraidedOperator
