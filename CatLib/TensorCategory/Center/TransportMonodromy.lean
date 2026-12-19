/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:20:56 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportRelation
public import CatLib.FusionCategory.CentralizerColumns

/-! # Detecting transportable module maps by monodromy -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "N" => reverseBraided (A := C)
variable {K : Center C ⥤ Center C} [K.Monoidal] (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    {Z W U : Center C} {A B : C}
variable {M : Type*} [Category* M] [MonoidalLeftAction C M] {m n p : M}
local notation "P" => Center.ofBraided C

def turn (X : C) (Z : Center C) : X ⊗ Z.1 ⟶ X ⊗ Z.1 :=
  (doubleBraiding ((P).obj X) Z).hom.f

theorem turn_tensor (X : C) (W : Center C) (A : C) :
    turn X (W ⊗ (N).obj A) = (α_ X W.1 A).inv ≫ turn X W ▷ A ≫ (α_ X W.1 A).hom := by
  have c : Centralizes ((P).obj X) ((N).obj A) := by
    apply Center.ext
    change (β_ X A).hom ≫ (β_ X A).inv = _
    exact Iso.hom_inv_id _
  unfold turn
  rw [doubleBraiding_tensor_of_centralizes _ _ _ c,Center.comp_f,Center.associator_inv_f]
  rfl

theorem central_of_turn {d : Z.1 ⟶ W.1}
    (h : ∀ X : C, turn X Z ≫ X ◁ d = X ◁ d ≫ turn X W) (X : C) :
    (d ▷ X) ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ (X ◁ d) := by
  apply (cancel_epi (β_ X Z.1).hom).mp
  rw [← Category.assoc,← BraidedCategory.braiding_naturality_right,Category.assoc,← Category.assoc (β_ X Z.1).hom]
  exact (h X).symm

def leftActionMap (X : C) (Z W : Center C) (f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n) :
    (X ⊗ Z.1) ⊙ₗ m ⟶ (X ⊗ W.1) ⊙ₗ n :=
  (αₗ X Z.1 m).hom ≫ X ⊴ₗ f ≫ (αₗ X W.1 n).inv

/-- Monodromy with every object in the positive section commutes with f. -/
def Compatible (Z W : Center C) (f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n) : Prop :=
  ∀ X : C, turn X Z ⊵ₗ m ≫ leftActionMap X Z W f = leftActionMap X Z W f ≫ turn X W ⊵ₗ n

theorem exists_coeff [RigidCategory C] (h : ModuleInternalHom C m n A)
    {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n} (c : Compatible Z W f) :
    ∃ d : Z ⟶ W ⊗ (N).obj A, f = evaluate d.f h.eval := by
  obtain ⟨d,hd⟩ := (h.actTarget W.1 (W.1ᘁ)).homEquiv.surjective f
  rw [← evaluate_hom] at hd
  refine ⟨⟨d,central_of_turn (W := W ⊗ (N).obj A) (Z := Z) (d := d) ?_⟩,hd.symm⟩
  intro X
  have q := c X
  unfold leftActionMap at q
  rw [← hd,← evaluate_left,← evaluate_pre,← evaluate_post] at q
  rw [evaluate_hom,evaluate_hom] at q
  have u := (h.actTarget (X ⊗ W.1) ((X ⊗ W.1)ᘁ)).homEquiv.injective q
  rw [turn_tensor]
  simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using
    congrArg (· ≫ (α_ X W.1 A).hom) u

theorem Compatible.moves [RigidCategory C] (h : ModuleInternalHom C m n A)
    {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n} (c : Compatible Z W f) : ∃ g, Moves e Z W f g := by
  obtain ⟨d,r⟩ := exists_coeff h c
  exact ⟨_,A,h.eval,d,r,rfl⟩

theorem Compatible.inverse {f : Z.1 ⊙ₗ m ≅ W.1 ⊙ₗ n}
    (c : Compatible Z W f.hom) : Compatible W Z f.inv := by
  intro X
  let t := (αₗ X Z.1 m) ≪≫ (actionLeft M X).mapIso f ≪≫ (αₗ X W.1 n).symm
  have a : turn X Z ⊵ₗ m ≫ t.hom = t.hom ≫ turn X W ⊵ₗ n := c X
  have b : leftActionMap X W Z f.inv = t.inv := by
    simp only [leftActionMap,t,Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,Category.assoc]
    rfl
  rw [b]
  apply (cancel_mono t.hom).mp
  rw [Category.assoc,t.inv_hom_id,Category.comp_id,Category.assoc,a,t.inv_hom_id_assoc]

theorem Compatible.move_iso [RigidCategory C] [NatTrans.IsMonoidal e.hom]
    (r : ∀ m n : M, ∃ A, Nonempty (ModuleInternalHom C m n A))
    (f : Z.1 ⊙ₗ m ≅ W.1 ⊙ₗ n) (c : Compatible Z W f.hom) :
    ∃ g : (K.obj Z).1 ⊙ₗ m ≅ (K.obj W).1 ⊙ₗ n, Moves e Z W f.hom g.hom := by
  obtain ⟨_,⟨a⟩⟩ := r m n
  obtain ⟨_,⟨b⟩⟩ := r n m
  obtain ⟨_,⟨u⟩⟩ := r m m
  obtain ⟨_,⟨v⟩⟩ := r n n
  obtain ⟨g,t⟩ := c.moves e a
  obtain ⟨i,s⟩ := (Compatible.inverse (f := f) c).moves e b
  have gi := t.comp s
  have ig := s.comp t
  rw [f.hom_inv_id] at gi
  rw [f.inv_hom_id] at ig
  exact ⟨⟨g,i,gi.unique u (Moves.identity e Z m),ig.unique v (Moves.identity e W n)⟩,t⟩

end CatLib.SectionTransport
