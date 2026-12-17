/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:32:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordProjection
public import CatLib.FusionCategory.Frobenius.ScalarGain
import CatLib.CategoryTheory.Semisimple.Closure

/-! # Uniform projections for repeated scalar lifts

Tensoring one retraction gives a splitting of each repeated embedding.
Apply the uniform word projection theorem to that embedding afresh at
each length, so the norm bound is independent of the number of factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory ScalarLift
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

/-- Repeating a split injection still gives a split injection. -/
theorem repeatMap_retraction {C : Type*} [Category* C] [MonoidalCategory C]
    {A X : C} (i : A ⟶ X) (r : X ⟶ A) (h : i ≫ r = 𝟙 A) (n : ℕ) :
    repeatMap i n ≫ repeatMap r n = 𝟙 _ := by
  induction n with
  | zero => simp [repeatMap]
  | succ n ih =>
    rw [repeatMap, repeatMap, tensorHom_comp_tensorHom, h, ih, id_tensorHom_id]
    rfl

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word}
    {p : PivotalStructure C} {v : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p v)
    {P B : C}

/-- One uniform constant controls the projections onto every tensor
power of the pullback used in Lemma 7.1. -/
theorem exists_repeated_projection {I : Type*} [Fintype I] {F : I → C}
    (frame : WordFrame Word F p v)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p v t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hp : Word P) (q : P ⟶ B) [Epi q] (hn : 𝟙 B ≠ 0)
    (D : SimpleClass C → C) (hd : ∀ a, Word (D a)) (u : ∀ a, D a ⟶ a.rep)
    [∀ a, Epi (u a)] (n : ℕ) :
    ∃ r, repeatMap (embed q) n ≫ r = 𝟙 _ ∧
      t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : IsSplitEpi q := ((IsMultifusionCategory.semisimple (k := k) P).quotient
    q (LocallyFinite.finite_length (k := k) B)).2
  let : Mono (embed q) := ScalarLift.mono q hn
  have hword := s.tensor hp (s.dual hp)
  obtain ⟨r, hr, -⟩ := t.exists_projection_of_frame frame ht hb hword (embed q) D hd u
  let : Mono (repeatMap (embed q) n) :=
    (IsSplitMono.mk' ⟨_, repeatMap_retraction _ _ hr n⟩).mono
  obtain ⟨r', hr', -, hsize⟩ := t.exists_projection_of_frame frame ht hb
    (actionWord_mem s hword s.unit n) (repeatMap (embed q) n) D hd u
  exact ⟨r', hr', hsize⟩

end CatLib.Frobenius.WordCoordinates
