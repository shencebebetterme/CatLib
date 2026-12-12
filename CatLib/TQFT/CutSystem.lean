module

public import CatLib.TQFT.HandleSewing
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Sewing all handles of a marked surface

Cut the leading handle first. A tuple `I : Fin g → SimpleClass C` records
the seam colors in cut order, appending `Xᵢ, Xᵢᘁ` to the boundary for each
cut. Reversing the cuts uses the positive braid of `handleSewing` at every
step. This gives an explicit linear equivalence between a direct sum of
genus-zero blocks and the original block, for this fixed cut system.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§§5.4–5.5, in particular the higher genus formula, Corollary 5.5.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical DirectSum
namespace CatLib.ModularFunctor

section Tuples
variable {S : Type*} {g : ℕ} (k : Type*) [Semiring k]
    (M : (Fin (g + 1) → S) → Type*) [∀ I, AddCommMonoid (M I)] [∀ I, Module k (M I)]

/-- Separate the first index of a tuple-indexed direct sum.
The component at `(i,I)` is the old component at `Fin.cons i I`. -/
def tupleDirectSum :
    (⨁ I, M I) ≃ₗ[k] ⨁ i : S, ⨁ I : Fin g → S, M (Fin.cons i I) :=
  DirectSum.lequivCongrLeft k (M := M)
    ((Equiv.sigmaEquivProd S (Fin g → S)).trans
      (Fin.consEquiv (fun _ : Fin (g + 1) => S))).symm ≪≫ₗ
  DirectSum.sigmaLcurryEquiv k
    (δ := fun (i : S) (I : Fin g → S) => M (Fin.cons i I))

theorem tupleDirectSum_apply (f : ⨁ I, M I) (i : S) (I : Fin g → S) :
    tupleDirectSum k M f i I = f (Fin.cons i I) := rfl

end Tuples

section Labels
variable {C : Type*} [Category* C] [HasZeroMorphisms C]
    [MonoidalCategory C] [RightRigidCategory C]

/-- A list `[X₀,X₀ᘁ, …, X₍g−1₎,X₍g−1₎ᘁ]` of the two exposed ends of each cut. -/
def handleLabels : {g : ℕ} → (Fin g → SimpleClass C) → List C
  | 0, _ => []
  | _ + 1, I => (I 0).rep :: ((I 0).repᘁ : C) :: handleLabels (Fin.tail I)

@[simp] theorem handleLabels_zero (I : Fin 0 → SimpleClass C) : handleLabels I = [] := rfl

/-- The first cut contributes `[Xᵢ,Xᵢᘁ]` before the remaining pairs. -/
@[simp] theorem handleLabels_cons {g : ℕ} (i : SimpleClass C) (I : Fin g → SimpleClass C) :
    handleLabels (Fin.cons i I) = [i.rep, (i.repᘁ : C)] ++ handleLabels I := by
  simp [handleLabels]
  rfl

/-- Cutting `g` handles adds exactly `2 * g` labels. -/
@[simp] theorem length_handleLabels {g : ℕ} (I : Fin g → SimpleClass C) :
    (handleLabels I).length = 2 * g := by
  induction g with
  | zero => simp
  | succ g ih => simp [handleLabels, ih, Nat.mul_succ]

end Labels

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "S" => SimpleClass C

/-- Transport the ordered boundary list of a block along `L = L'`. -/
def blockLabelsEq (g : ℕ) {L L' : List C} (e : L = L') :
    block k C g L ≃ₗ[k] block k C g L' := by
  subst L'
  exact LinearEquiv.refl _ _

variable [BraidedCategory C]

/-- Sewing a complete system of cuts realizes
`⨁ I : Fin g → SimpleClass C, V(0,L ++ handleLabels I) ≃ₗ[k] V(g,L)`. -/
def allHandleSewing : (g : ℕ) → (L : List C) →
    (⨁ I : Fin g → S, block k C 0 (L ++ handleLabels I)) ≃ₗ[k] block k C g L
  | 0, L =>
    DirectSum.lid k (block k C 0 (L ++ [])) (Fin 0 → S) ≪≫ₗ
    blockLabelsEq k C 0 (List.append_nil L)
  | g + 1, L =>
    tupleDirectSum k (fun I : Fin (g+1) → S => block k C 0 (L ++ handleLabels I)) ≪≫ₗ
    DirectSum.congrLinearEquiv (fun i : S =>
      DirectSum.congrLinearEquiv (fun I : Fin g → S =>
        blockLabelsEq k C 0 (L := L ++ handleLabels (Fin.cons i I))
          (L' := (L ++ [i.rep, (i.repᘁ : C)]) ++ handleLabels I)
          (by rw [handleLabels_cons, List.append_assoc])) ≪≫ₗ
      allHandleSewing g (L ++ [i.rep, (i.repᘁ : C)])) ≪≫ₗ
    handleSewing k C g L

/-- The dimension of a block is the sum of the genus-zero dimensions over all
`g`-tuples of simple labels at a complete set of cuts. -/
theorem allHandleSewing_finrank (g : ℕ) (L : List C) :
    Module.finrank k (block k C g L) =
      ∑ I : Fin g → S, Module.finrank k (block k C 0 (L ++ handleLabels I)) := by
  rw [← (allHandleSewing k C g L).finrank_eq]
  exact Module.finrank_directSum k _

end CatLib.ModularFunctor
