/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:58:55 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.ClosedMatrix
public import CatLib.RepresentationTheory.PartitionDiagram.YoungPolynomial
public import CatLib.RepresentationTheory.PartitionDiagram.Semisimple

/-! # The cup-cap formula for closing a row

For a basis diagram, categorical closure multiplies the empty diagram by
a power of the parameter. The trace computed by counting exact equality
patterns is polynomial too. At every natural number the two coincide by
matrix contraction, so the resulting polynomials agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000
variable {k : Type} [Field k] {A : Type} [Fintype A] {t : k}

private abbrev middle (P : Setoid (A ⊕ A)) := parallel P (graph (Equiv.refl A))

private def exponent (P : Setoid (A ⊕ A)) : ℕ :=
  loops (middle P) (cap A) + loops (cup A) (compose (middle P) (cap A))

omit [Fintype A] in
private theorem glue_closed (t : k) (P : Setoid (A ⊕ A)) :
    glue t (Finsupp.single (cup A) 1) (glue t (Finsupp.single (middle P) 1)
      (Finsupp.single (cap A) 1)) =
      Finsupp.single (graph (Equiv.refl Empty)) (t ^ exponent P) := by
  rw [glue_single,glue_single,exponent,pow_add,one_mul,one_mul,one_mul]
  congr 1
  apply Setoid.ext
  rintro (a|a) <;> exact Empty.elim a

private theorem power_nat (k : Type) [Field k] (n : ℕ) (P : Setoid (A ⊕ A)) :
    (n:k) ^ exponent P = close (n:k) (Finsupp.single P 1) := by
  let u : Empty → Fin n := Empty.elim
  have e := congrArg (fun f => evaluate k n f u u) (glue_closed (n:k) P)
  erw [evaluate_glue,evaluate_glue,evaluate_single,evaluate_single,evaluate_single,
    one_smul,one_smul,one_smul,middle,evaluate_single,Matrix.smul_apply,
    matrix_graph,ite_eq_left (show u = u ∘ Equiv.refl Empty from rfl),smul_eq_mul,mul_one] at e
  rw [close_nat,evaluate_single,one_smul]
  refine e.symm.trans (Eq.trans ?_ (matrix_close k n P u u))
  let lhs (s : Fintype (A ⊕ A → Fin n)) :=
    letI := s
    (matrix (Fin n) k (cup A) * (matrix (Fin n) k (middle P) * matrix (Fin n) k (cap A))) u u
  exact congrArg lhs (Subsingleton.elim
    (@Pi.instFintype (A ⊕ A) (fun _ => Fin n) (fun _ _ => Classical.propDecidable _)
      inferInstance fun _ => inferInstance) inferInstance)

variable [CharZero k]

private theorem close_basis (t : k) (P : Setoid (A ⊕ A)) :
    close t (Finsupp.single P 1) = t ^ exponent P := by
  have e : closurePolynomial (Finsupp.single P (1:k)) = X ^ exponent P := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_
    rintro _ ⟨n,rfl⟩
    rw [Set.mem_ofPred_eq,closurePolynomial_eval,eval_pow,eval_X,power_nat]
  rw [← closurePolynomial_eval,e,eval_pow,eval_X]

omit [CharZero k] in
theorem crossed_cap (X : Row t) :
    (β_ X X).hom ≫ (rowPairing X).evaluation' = (rowPairing X).evaluation' := by
  let c := diagram (X := join X X) (Y := empty t) (cap X)
  change relabel (X := join X X) (Y := join X X) (Equiv.sumComm X X) ≫ c = c
  conv => rhs; rw [← Category.comp_id c]
  symm
  apply diagram_natural (W := join X X) (X := empty t) (Y := join X X) (Z := empty t)
    (cap X) (cap X) (Equiv.sumComm X X) (Equiv.refl (empty t))
  intro n x y
  unfold matrix
  apply if_congr _ rfl rfl
  exact (respects_cap _ _).trans (eq_comm.trans (respects_cap _ _).symm)

theorem row_closure {X : Row t} (f : X ⟶ X) :
    (rowPairing X).coevaluation' ≫ f ▷ X ≫ (β_ X X).hom ≫ (rowPairing X).evaluation' =
      close t f • 𝟙 (𝟙_ (Row t)) := by
  rw [crossed_cap]
  induction f using hom_induction with
  | zero => simp
  | add _ _ i j => simp [i,j,Preadditive.add_comp,Preadditive.comp_add,add_smul]
  | smul _ _ i => simp [i,Linear.smul_comp,Linear.comp_smul,smul_smul]
  | basis P =>
    rw [whisker_right,← relabel_refl X,relabel,juxtapose_diagram]
    change glue t (Finsupp.single (cup X) 1) (glue t (Finsupp.single (middle P) 1)
      (Finsupp.single (cap X) 1)) =
      close t (Finsupp.single P 1) • Finsupp.single (graph (Equiv.refl Empty)) (1:k)
    rw [glue_closed,close_basis,Finsupp.smul_single,smul_eq_mul,mul_one]

end CatLib.PartitionDiagram
