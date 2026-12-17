/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:54:53 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Stable
public import CatLib.RepresentationTheory.PartitionDiagram.Dimension

/-! # The parameter-independent pairing of Young summands

Cut a row down by a Young projector in its permutation algebra.
On the diagram basis, the two commuting permutation actions introduce
no closed components. Thus the dimension of the morphism space between
two such summands is independent of the parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] {A B : Type} [Fintype A] [Fintype B]

theorem loops_perm_left (σ : Equiv.Perm A) (P : Setoid (A ⊕ B)) :
    loops (graph σ) P = 0 := by
  have e := (assoc (graph σ.symm) (graph σ) P).1
  rw [(graph_comp _ _).1,(graph_comp _ _).2,Equiv.symm_trans_self,(id_comp P).1] at e
  omega

theorem loops_perm_right (P : Setoid (A ⊕ B)) (σ : Equiv.Perm B) :
    loops P (graph σ) = 0 := by
  have e := (assoc P (graph σ) (graph σ.symm)).1
  rw [(graph_comp _ _).1,(graph_comp _ _).2,Equiv.self_trans_symm,(comp_id P).1] at e
  omega

variable (t u : k) {r s : ℕ}

/-- The same permutation combination in the diagram basis at each parameter. -/
def permVector (a : k[Equiv.Perm (Fin r)]) : Diagrams k (Fin r) (Fin r) :=
  (permutationAction (standard t r) a).asHom

theorem permVector_of (σ : Equiv.Perm (Fin r)) :
    permVector t (MonoidAlgebra.of k _ σ) = Finsupp.single (graph σ) 1 :=
  (rows t).map_injective (permMap_of (standard t r) σ)

theorem perm_left (a : k[Equiv.Perm (Fin r)]) (f : Diagrams k (Fin r) (Fin s)) :
    glue t (permVector t a) f = glue u (permVector u a) f := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [permVector]
  | add a b ha hb =>
    have e (v : k) : permVector v (a+b) = permVector v a + permVector v b :=
      congrArg End.asHom (map_add (permutationAction (standard v r)) a b)
    rw [e,e,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,ha,hb]
  | single σ c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def]
    have e (v : k) : permVector v (c • MonoidAlgebra.of k _ σ) =
        c • permVector v (MonoidAlgebra.of k _ σ) :=
      congrArg End.asHom (map_smul (permutationAction (standard v r)) c _)
    rw [e,e,permVector_of,permVector_of,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply]
    congr 1
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single P b => rw [glue_single,glue_single,loops_perm_left,pow_zero,pow_zero]

theorem perm_right (f : Diagrams k (Fin r) (Fin s)) (a : k[Equiv.Perm (Fin s)]) :
    glue t f (permVector t a) = glue u f (permVector u a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [permVector]
  | add a b ha hb =>
    have e (v : k) : permVector v (a+b) = permVector v a + permVector v b :=
      congrArg End.asHom (map_add (permutationAction (standard v s)) a b)
    rw [e,e,map_add,map_add,ha,hb]
  | single σ c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def]
    have e (v : k) : permVector v (c • MonoidAlgebra.of k _ σ) =
        c • permVector v (MonoidAlgebra.of k _ σ) :=
      congrArg End.asHom (map_smul (permutationAction (standard v s)) c _)
    rw [e,e,permVector_of,permVector_of,map_smul,map_smul]
    congr 1
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy]
    | single P b => rw [glue_single,glue_single,loops_perm_right,pow_zero,pow_zero]

variable [CharZero k] (p : Nat.Partition r) (q : Nat.Partition s)

/-- A Young summand uses the unmodified projector on the entire row.
The object labeled by p is its leading summand. -/
theorem exists_piece :
    ∃ V : DeligneRep t, ∃ a : Retract V ((rows t).obj (standard t r)),
      a.r ≫ a.i = permMap (standard t r) (Specht.projector k p) := by
  let E := permMap (standard t r) (Specht.projector k p)
  have id : E ≫ E = E := by rw [← permMap_mul, Specht.projector_idem]
  obtain ⟨V,i,f,hi,hf⟩ := IsIdempotentComplete.idempotents_split _ E id
  exact ⟨V,⟨i,f,hi⟩,hf⟩

def piece : DeligneRep t := (exists_piece t p).choose

def pieceRetract : Retract (piece t p) ((rows t).obj (standard t r)) :=
  (exists_piece t p).choose_spec.choose

theorem piece_projector :
    (pieceRetract t p).r ≫ (pieceRetract t p).i =
      permMap (standard t r) (Specht.projector k p) :=
  (exists_piece t p).choose_spec.choose_spec

theorem piece_inRows : InRows r (piece t p) :=
  ⟨_,(card_standard t r).le,⟨pieceRetract t p⟩⟩

end CatLib.PartitionDiagram
