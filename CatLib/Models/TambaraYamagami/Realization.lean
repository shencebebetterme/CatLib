/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:24:07 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Recoupling
public import CatLib.Models.GradedVec.LineDecomposition
public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionCategory.Grothendieck.TableRealization

/-! # The Tambara–Yamagami fusion category

For a finite abelian group `A`, a symmetric nondegenerate bicharacter `χ`
and `(Fintype.card A : k) * τ ^ 2 = 1`, the normalized recoupling defines
an associator on `Label A`-graded spaces. The alternating vacuum entries
give duals for all homogeneous lines, hence for arbitrary finite sums.
See Tambara and Yamagami, *Tensor Categories with Fusion Rules of
Self-Duality for Finite Abelian Groups* (1998).
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory MonoidalCategory
namespace CatLib.TambaraYamagami

open Label

variable {A k : Type z} [AddCommGroup A] [DecidableEq A] [Fintype A] [Field k]
    (χ : A → A → kˣ) (τ : k) [IsParameterPair χ τ]

/-- Finite graded spaces with associator `fSymbol χ τ` and tensor unit in degree `.grp 0`. -/
abbrev Category := (recoupling χ τ).Space

/-- The simple object `L x` concentrated in degree `x : Label A`. -/
abbrev line (x : Label A) : Category χ τ := GradedVec.line k x

instance simple_line (x : Label A) : Simple (line χ τ x) := GradedVec.simple_line k x

/-- The labels bijectively parametrize the simple isomorphism classes. -/
def simpleEquiv : Label A ≃ SimpleClass (Category χ τ) := GradedVec.simpleClassEquiv k

/-- The rank is `Fintype.card A + 1`, including the distinguished self-dual line. -/
theorem rank : Nat.card (SimpleClass (Category χ τ)) = Fintype.card A + 1 := by
  rw [← Nat.card_congr (simpleEquiv χ τ), Nat.card_eq_fintype_card, card_label]

/-- The alternating vacuum coefficient is `1` in the group sector and `τ` on the extra line. -/
theorem vacuum_forward (x : Label A) :
    (recoupling χ τ).F x (dual x) x x (rules A).vacuum (rules A).vacuum =
      if x = duality then τ else 1 := by
  change fSymbol χ τ x (dual x) x x (.grp 0) (.grp 0) = _
  cases x <;> simp [dual, fSymbol, IsSymmetricBicharacter.map_zero_left (χ := χ)]

/-- The inverse coefficient for the reversed alternating triple is the same scalar. -/
theorem vacuum_inverse (x : Label A) :
    (recoupling χ τ).G (dual x) x (dual x) (dual x) (rules A).vacuum (rules A).vacuum =
      (recoupling χ τ).F x (dual x) x x (rules A).vacuum (rules A).vacuum := by
  rw [vacuum_forward]
  change fSymbol χ⁻¹ τ (dual x) x (dual x) (dual x) (.grp 0) (.grp 0) = _
  cases x <;> simp [dual, fSymbol, IsSymmetricBicharacter.map_zero_left (χ := χ)]

/-- The dual of `line χ τ (.grp a)` is the line of degree `.grp (-a)`.
The coevaluation for the extra line has coefficient `τ⁻¹`. -/
@[instance_reducible] def linePairing (x : Label A) :
    ExactPairing (line χ τ x) (line χ τ (dual x)) :=
  (recoupling χ τ).exactPairingOfVacuum x (dual x) (vacuum_unique x)
    (by rw [vacuum_forward]; split <;> simp [IsParameterPair.tau_ne_zero (χ := χ)])
    (vacuum_inverse χ τ x)

/-- Extend the exact pairings of homogeneous lines across finite biproducts. -/
instance rigidCategory : RigidCategory (Category χ τ) :=
  (recoupling χ τ).rigidOfDualLabels dual dual_dual (linePairing χ τ)

/-- The Tambara–Yamagami fusion structure over the original field `k`. -/
instance fusionStructure : FusionCategory k (Category χ τ) :=
  FusionCategory.ofExisting k (Category χ τ)

/-- The morphism space `L z ⟶ L x ⊗ L y` has dimension `fusion x y z`. -/
theorem line_multiplicity (x y z : Label A) :
    Module.finrank k (line χ τ z ⟶ line χ τ x ⊗ line χ τ y) = fusion x y z :=
  ((rules A).line_multiplicity (k := k) x y z).trans (slots_card x y z)

/-- The fibre in degree `z` of the tensor of the two lines has dimension `fusion x y z`. -/
theorem tensor_fiber_finrank (x y z : Label A) :
    Module.finrank k (FusionChannels.Fiber (show Category χ τ from line χ τ x ⊗ line χ τ y) z) =
      fusion x y z :=
  (FusionMultiplicity.homFromLine z (show Category χ τ from line χ τ x ⊗ line χ τ y)).finrank_eq.symm.trans
    (line_multiplicity χ τ x y z)

section Products

open CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The group lines multiply by addition of degrees, `L a ⊗ L b ≅ L (a + b)`. -/
def groupTensorGroup (a b : A) :
    line χ τ (.grp a) ⊗ line χ τ (.grp b) ≅ line χ τ (.grp (a + b)) := by
  apply GradedVec.isoLineOfFinrank
  intro i
  exact (tensor_fiber_finrank χ τ (.grp a) (.grp b) i).trans (by cases i <;> simp)

/-- Left translation by a group line preserves the extra simple `M`. -/
def groupTensorDuality (a : A) :
    line χ τ (.grp a) ⊗ line χ τ .duality ≅ line χ τ .duality := by
  apply GradedVec.isoLineOfFinrank
  intro i
  exact (tensor_fiber_finrank χ τ (.grp a) .duality i).trans (by cases i <;> simp)

/-- Right translation also gives `M ⊗ L a ≅ M`. -/
def dualityTensorGroup (a : A) :
    line χ τ .duality ⊗ line χ τ (.grp a) ≅ line χ τ .duality := by
  apply GradedVec.isoLineOfFinrank
  intro i
  exact (tensor_fiber_finrank χ τ .duality (.grp a) i).trans (by cases i <;> simp)

/-- The tensor square `M ⊗ M ≅ ⨁ fun a : A => L a` contains every group line once. -/
def dualityTensorDuality :
    line χ τ .duality ⊗ line χ τ .duality ≅ ⨁ fun a : A => line χ τ (.grp a) := by
  refine GradedVec.isoBiproductOfLines _ (fun a : A => Label.grp a) ?_
  intro i
  exact (tensor_fiber_finrank χ τ .duality .duality i).trans (by cases i <;> simp)

end Products

variable {n : ℕ} (e : Fin n ≃ Label A)

/-- For any numbering `e` the categorical multiplication table is precisely `table e`. -/
theorem categoryTable_eq :
    categoryTable k ((recoupling χ τ).numbering e) = table e := by
  funext i j l
  exact ((recoupling χ τ).categoryTable_numbering e i j l).trans (slots_card _ _ _)

/-- Over an algebraically closed field this identifies the integral based ring
of `table e` with the Grothendieck ring, sending each label to its simple line. -/
def realization [IsAlgClosed k] : FusionTable.Realization k (table_laws e) :=
  FusionTable.Realization.ofTable k (table_laws e) (Category χ τ)
    ((recoupling χ τ).numbering e) (categoryTable_eq χ τ e)

end CatLib.TambaraYamagami
