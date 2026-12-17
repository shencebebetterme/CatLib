/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:23:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TargetCover
public import CatLib.FusionCategory.Frobenius.DiagonalWords

/-! # Marking each positive power of the acting object separately -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter NumberField Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor centerRigid FusionCategory.center
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (P : TargetTags ℂ E) (U : Center C)

structure MarkedPowers where
  term : ∀ n, P.Tag (pair ℂ T (power U n).1)
  simple : ∀ j : SimpleClass (Center C), P.Tag (pair ℂ T j.rep.1)

namespace MarkedPowers
variable {T P U} (a : MarkedPowers T P U)

local notation "B" => P.bare (obj ℂ T)
local notation "L" => SimpleClass (Center C)

def X (n : ℕ) := P.word (a.term n)
def Y (j : L) := P.word (a.simple j)

omit [T.tensor.obj.Monoidal] in
theorem mem (n : ℕ) : P.Word (a.X n) := P.word_mem (a.term n)
omit [T.tensor.obj.Monoidal] in
theorem simple_mem (j : L) : P.Word (a.Y j) := P.word_mem (a.simple j)

def step (n : ℕ) : a.X 0 ⊗ a.X n ⟶ a.X (n+1) :=
  InducedCategory.homMk (join ℂ T U.1 (power U n).1)

variable [Fintype (SimpleClass C)]

def act (n : ℕ) : a.X n ⊗ B ⟶ B :=
  InducedCategory.homMk (action ℂ T (power U n).1)

def simpleAct (j : L) : a.Y j ⊗ B ⟶ B :=
  InducedCategory.homMk (action ℂ T j.rep.1)

theorem step_act (n : ℕ) :
    a.X 0 ◁ a.act n ≫ a.act 0 =
      (α_ (a.X 0) (a.X n) B).inv ≫ a.step n ▷ B ≫ a.act (n+1) :=
  InducedCategory.hom_ext (action_tensor ℂ T U.1 (power U n).1)

def gather (W : P.Obj) : ∀ n, actionWord (a.X 0) W (n+1) ⟶ a.X n ⊗ W
  | 0 => 𝟙 _
  | n + 1 => a.X 0 ◁ gather W n ≫ (α_ (a.X 0) (a.X n) W).inv ≫ a.step n ▷ W

variable {W : P.Obj}

theorem iterate (q : W ⟶ B) (n : ℕ) :
    iteratedAction (a.act 0) q (n+1) = a.gather W n ≫ a.X n ◁ q ≫ a.act n := by
  induction n with
  | zero => rw [gather, Category.id_comp]; rfl
  | succ n ih =>
    rw [iteratedAction,ih,whiskerLeft_comp,whiskerLeft_comp,Category.assoc,Category.assoc,
      step_act,associator_inv_naturality_right_assoc,whisker_exchange_assoc,gather,
      Category.assoc,Category.assoc]

omit [Fintype (SimpleClass C)] in
theorem gather_good (s : WordMoves P.Word) (hj : ∀ n, s.good (a.step n))
    (hW : P.Word W) (n : ℕ) : s.good (a.gather W n) := by
  induction n with
  | zero => exact s.id (s.tensor (a.mem 0) hW)
  | succ n ih =>
    rw [gather,← id_tensorHom,← tensorHom_id]
    exact s.comp (s.prod (s.id (a.mem 0)) ih)
      (s.comp (s.assoc (a.mem 0) (a.mem n) hW).2 (s.prod (hj n) (s.id hW)))


def row (n : ℕ) (r : BlockFrame SimpleClass.rep (power U n)) (j : Fin r.size) :
    a.X n ⟶ a.Y (r.label j) :=
  InducedCategory.homMk (T.tensor.obj.map (rightAdjointMate (r.ι j).f ×ₘ (r.π j).f.mop))

theorem sum_act (n : ℕ) (r : BlockFrame SimpleClass.rep (power U n)) :
    ∑ j, a.row n r j ▷ B ≫ a.simpleAct (r.label j) = a.act n := by
  have id : ∑ j, (r.π j).f ≫ (r.ι j).f = 𝟙 (power U n).1 := by
    have h := congrArg (fun f => (Center.forget C).map f) r.total
    simp only [CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id] at h
    exact h
  apply P.eval.map_injective
  rw [Functor.map_sum]
  exact action_sum ℂ T (power U n).1 (fun j => (r.label j).rep.1)
    (fun j => (r.ι j).f) (fun j => (r.π j).f) id

structure Bounded (s : WordMoves P.Word) (δ : ℂ) : Prop where
  join : ∀ n, s.good (a.step n)
  rows : ∀ n, ∃ r : BlockFrame SimpleClass.rep (power U n),
    ∀ j, s.good (δ • a.row n r j)

theorem expansion {s : WordMoves P.Word} {δ : ℂ} (h : a.Bounded s δ)
    (hW : P.Word W) (q : W ⟶ B) (i : B ⟶ W) (m : ℕ) (hm : 0 < m) :
    ∃ (N : ℕ) (j : Fin N → L) (g : ∀ u, actionWord (a.X 0) W m ⟶ a.Y (j u) ⊗ W),
      (∀ u, s.good (δ • g u)) ∧
        iteratedAction (a.act 0) q m ≫ i =
          ∑ u, g u ≫ a.Y (j u) ◁ q ≫ a.simpleAct (j u) ≫ i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨r,hr⟩ := h.rows n
  refine ⟨r.size,r.label,fun j => a.gather W n ≫ a.row n r j ▷ W,fun j => ?_,?_⟩
  · rw [← Linear.comp_smul,← MonoidalLinear.smul_whiskerRight,← tensorHom_id]
    exact s.comp (a.gather_good s h.join hW n) (s.prod (hr j) (s.id hW))
  · rw [a.iterate,← a.sum_act n r,Preadditive.comp_sum,Preadditive.comp_sum,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [whisker_exchange_assoc]
    simp only [Category.assoc]

end MarkedPowers
end CatLib.Frobenius.DiagonalObject
