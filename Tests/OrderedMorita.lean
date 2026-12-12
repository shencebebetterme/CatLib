import CatLib.TwoCategory.Morita.Ordered.Centralizer
import CatLib.TwoCategory.Morita.Ordered.External
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! # Client tests for Morita theory of ordered monoids -/
namespace CatLib.TwoCategory.Gray.Ordered.Tests
open CategoryTheory
open scoped Pointwise

noncomputable section
def allNat : Gray.Algebra (gray (Set ℕ)) ⟨Set.univ⟩ :=
  algebra (Set.subset_univ _) (Set.subset_univ _)

def single : Gray.Algebra (gray (Set ℕ)) ⟨1⟩ :=
  algebra le_rfl (one_mul _).le

example : Biequivalence (Alg (Set ℕ)) (Ordered.Mod (Set ℕ)) :=
  morita _

example (n : ℕ) :
    (Reflection.ofAlgebra allNat).internalHom (free allNat {n}) =
      (Set.univ : Set ℕ) * {n} := rfl

example (x : Bimodule single allNat) (y : Bimodule allNat single) :
    Limits.IsColimit (balancing x y) := relativeIsColimit x y

example (F : (modules single).Maps (modules allNat)) (n : ℕ) :
    (F.val (free single {n})).obj = (F.val (regular single)).obj * {n} := by
  exact congrArg Module.obj (F.property (regular single) {n})

/-- Commutativity rules out equivalence between two different algebras here. -/
example : ¬ (∃ F : (modules single).Maps (modules allNat),
    ∃ G : (modules allNat).Maps (modules single),
      RightAction.thenMap F G = (modules single).identity ∧
      RightAction.thenMap G F = (modules allNat).identity) := by
  rw [morita_iff]
  rintro ⟨x, y, h, k⟩
  have p : y.val * x.val = 1 := congrArg Subtype.val h
  have q : x.val * y.val = Set.univ := congrArg Subtype.val k
  rw [mul_comm, p] at q
  have z : (0 : ℕ) ∈ (1 : Set ℕ) := q.symm ▸ (Set.mem_univ 0)
  exact Nat.zero_ne_one z

example (g : (RightAction.regular (Set ℕ)).Centralizer) (s : Set ℕ) :
    g.val s = s * g.val 1 :=
  (RightAction.centralizer_formula (RightAction.regular (Set ℕ)).identity 1 rfl g s).symm

#print axioms module_ext
#print axioms cyclic
#print axioms eilenbergWatts
#print axioms evaluate_comp
#print axioms relative_assoc
#print axioms relative_left
#print axioms relative_right
#print axioms relativeIsColimit
#print axioms morita_iff
#print axioms wattsBiequivalence
#print axioms Reflection.represents
#print axioms Reflection.internalEnd
#print axioms Reflection.reconstruction
#print axioms Reflection.ofAlgebra
#print axioms Reflection.recover
#print axioms onHom_comp
#print axioms comparison
#print axioms reconstruct
#print axioms comparison_isBiequivalence
#print axioms morita
#print axioms RightAction.translate_mul
#print axioms RightAction.doubleCentralizer
#print axioms RightAction.regularDoubleCentralizer

end
end CatLib.TwoCategory.Gray.Ordered.Tests
