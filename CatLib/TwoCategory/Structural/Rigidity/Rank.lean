/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:13:40 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Torsion
public import CatLib.TwoCategory.Pointed.Graded.Loops
public import CatLib.FusionCategory.Finiteness.PointedRank

/-! # Bounded-rank finiteness for pointed scalar skeletons

Use the rank `|π₀| * rk(Ω)` of Décoppet et al.,
*The Classification of Fusion 2-Categories*, Definition 4.11
(https://arxiv.org/abs/2411.05907). For the underlying graded
2-vector spaces it equals the number of degrees. The equivalence
relation on presentations is existence of a monoidal biequivalence
between their scalar skeletons. We vary the group, its carrier, and
the pentagon modification.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

open CategoryTheory
universe v u

/-- A finite group and a pointed pentagon modification over a fixed field. -/
structure Presentation (k : Type u) [Field k] where
  grades : Type v
  [group : Group grades]
  [finite : Finite grades]
  model : Model grades kˣ

attribute [instance] Presentation.group Presentation.finite

namespace Presentation
variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Rank is evaluated on the graded bicategory with unit in degree one.
The component set and the simple classes of the unit loops are counted separately. -/
def rank (X : Presentation k) : ℕ :=
  Nat.card (Components k (GradedTwoVect k X.grades)) *
    Nat.card (SimpleClass (GradedTwoVect.delta k (1 : X.grades) ⟶
      GradedTwoVect.delta k (1 : X.grades)))

/-- Every degree is a separate component, and the unit has one simple loop. -/
theorem rank_eq (X : Presentation k) : X.rank = Nat.card X.grades := by
  rw [rank, ← Nat.card_congr (GradedTwoVect.components k X.grades),
    GradedTwoVect.loop_rank _ (GradedTwoVect.simple_delta k _), mul_one]

/-- A monoidal biequivalence preserves the rank calculated on graded 2-vector spaces. -/
theorem rank_invariant {X Y : Presentation k} (e : MonoidalBiequivalence X.model Y.model) :
    X.rank = Y.rank := by
  rw [rank_eq,rank_eq]
  exact Nat.card_congr e.iso.toEquiv

end Presentation

/-- The common label set for a fixed rank in any object universe. -/
abbrev Labels (n : ℕ) := ULift.{v} (Fin n)

/-- A multiplication table on the labels and an admissible table of scalar roots. -/
abbrev Code (k : Type u) [Field k] (n : ℕ) :=
  Σ g : Group (Labels.{v} n), letI := g; Data (Labels.{v} n) k

theorem finite_codes (k : Type u) [Field k] (n : ℕ) : Finite (Code.{v} k n) := by
  let := finite_groupLaws (Labels.{v} n)
  let : ∀ g : Group (Labels.{v} n), letI := g; Finite (Data (Labels.{v} n) k) :=
    fun _ => finite_data _ k
  unfold Code
  infer_instance

variable {k : Type u} [Field k] {n : ℕ}

/-- Evaluate a finite table as a pointed presentation. -/
def decode (c : Code.{v} k n) : Presentation.{v} k := by
  letI := c.1
  exact ⟨Labels.{v} n,realize c.2⟩

variable [IsAlgClosed k]

theorem decode_rank (c : Code.{v} k n) : (decode c).rank = n := by
  rw [Presentation.rank_eq]
  change Nat.card (ULift.{v} (Fin n)) = n
  rw [Nat.card_ulift,Nat.card_fin]

/-- Enumerating group laws and torsion tables supplies an actual representative
for every presentation of the given rank. -/
theorem exists_code (X : Presentation.{v} k) :
    ∃ c : Code.{v} k X.rank, Nonempty (MonoidalBiequivalence (decode c).model X.model) := by
  let := Fintype.ofFinite X.grades
  let e : Labels.{v} X.rank ≃ X.grades :=
    Equiv.ulift.trans (Fintype.equivFinOfCardEq (by rw [X.rank_eq,Nat.card_eq_fintype_card])).symm
  let g := e.group
  let i := e.mulEquiv
  let L := Model.twist (pullback_cocycle X.model.cocycle i.toMonoidHom)
    (X.model.normalized.pullback i.toMonoidHom)
  let E : MonoidalBiequivalence L X.model :=
    MonoidalBiequivalence.ofRelabelling i (fun _ _ _ => 1) fun a b c d => by
      change X.model.scalar (i a) (i b) (i c) (i d) = _
      simp [fourCoboundary]
  obtain ⟨t,⟨F⟩⟩ := exists_table L
  let D : MonoidalBiequivalence L (realize t) :=
    ⟨MonoidHom.id _, F, (relabel_biequivalence_iff kˣ _).mpr Function.bijective_id⟩
  exact ⟨⟨g,t⟩,⟨D.inverse.comp E⟩⟩

/-- Presentations up to a rank bound, with no prescribed carrier for the group. -/
abbrev Bounded (k : Type u) [Field k] [IsAlgClosed k] (b : ℕ) :=
  {X : Presentation.{v} k // X.rank ≤ b}

/-- The relation used in counting is existence of a monoidal biequivalence,
allowing the degrees to be relabelled. -/
def boundedSetoid (k : Type u) [Field k] [IsAlgClosed k] (b : ℕ) :
    Setoid (Bounded.{v} k b) where
  r X Y := Nonempty (MonoidalBiequivalence X.val.model Y.val.model)
  iseqv := {
    refl := fun X => ⟨⟨_, Gauge.identity X.val.model,
      (relabel_biequivalence_iff kˣ _).mpr Function.bijective_id⟩⟩
    symm := fun ⟨e⟩ => ⟨e.inverse⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.comp f⟩ }

abbrev Classes (k : Type u) [Field k] [IsAlgClosed k] (b : ℕ) :=
  Quotient (boundedSetoid.{v} k b)

/-- Codes of every rank through `b`, including the empty family for rank zero. -/
abbrev Catalogue (k : Type u) [Field k] (b : ℕ) :=
  Σ n : Fin (b+1), Code.{v} k n.val

omit [IsAlgClosed k] in
theorem finite_catalogue (b : ℕ) : Finite (Catalogue.{v} k b) := by
  let : ∀ n : Fin (b+1), Finite (Code.{v} k n.val) := fun _ => finite_codes _ _
  unfold Catalogue
  infer_instance

/-- Send an admissible code to the equivalence class of its model. -/
def classify {b : ℕ} (c : Catalogue.{v} k b) : Classes.{v} k b :=
  Quotient.mk _ ⟨decode c.2,(decode_rank c.2).le.trans (Nat.le_of_lt_succ c.1.isLt)⟩

theorem classify_surjective (b : ℕ) :
    Function.Surjective (classify (k := k) (b := b) : Catalogue.{v} k b → _) := by
  intro X
  induction X using Quotient.inductionOn with
  | _ X =>
    obtain ⟨c,e⟩ := exists_code X.val
    exact ⟨⟨⟨X.val.rank,Nat.lt_succ_of_le X.property⟩,c⟩,Quotient.sound e⟩

/-- Finitely many scalar pointed models of bounded rank, up to monoidal
biequivalence, even with varying grading group and degree universe. -/
theorem finite_bounded_rank (k : Type u) [Field k] [IsAlgClosed k] (b : ℕ) :
    Finite (Classes.{v} k b) := by
  let := finite_catalogue.{v} (k := k) b
  exact Finite.of_surjective _ (classify_surjective b)

end CatLib.TwoCategory.Structural.Rigidity
