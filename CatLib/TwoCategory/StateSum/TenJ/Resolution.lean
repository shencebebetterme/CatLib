/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:08:29 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Dimension
public import CatLib.TwoCategory.StateSum.TenJ.Factor
public import CatLib.TwoCategory.StateSum.TenJ.Sewing

/-! # Total factorization through simple objects and strands

Douglas–Reutter, Corollaries B.6–B.7. The multiplicity formula and
the endomorphism identity use the same coefficients as the state
sum. The final statement cuts any 2-morphism and sews it back.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray TenJ
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {S : Surface G}
  (k : Type*) [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
  {A D : B}

/-- Nondegeneracy in each hom category gives a perfect pairing of
oppositely oriented 2-morphisms. -/
theorem Surface.strandPerfect (S : Surface G) (f g : A ⟶ D) :
    ((S.trace k lin A D).contraction f g).IsPerfPair := by
  let := LocallyFiniteSemisimple.finite (k := k) A D
  exact CyclicTrace.perfect _ _ _ (S.radical k lin f g) (S.radical k lin g f)

variable (c : S.Circular) [CharZero k] [Fintype (Edge B)] [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ D))]
  [∀ x : Edge B, Fintype (SimpleClass (A ⟶ x.obj))]

local notation "Paths" => Factor (Edge.obj (B := B)) A D

include c in
/-- DR B.6. Each multiplicity counts factorizations with the indicated
pair of simple strands at a simple intermediate object. -/
theorem Surface.Circular.factor_dimension (f : A ⟶ D) :
    ∑ p : Paths, Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin) p *
      (Module.finrank k (p.composite ⟶ f) : k) = S.dim k lin f := by
  rw [Factor.sum_composite S k lin Edge.obj (fun x => x.weight k S lin) f]
  simp_rw [S.dual_composite k lin f, c.dim_star k lin]
  rw [c.precomposition k lin, c.dim_star k lin]

include c

/-- DR B.7. Averaging all factorizations and contracting each
basis against its trace dual recovers the identity of `f`. -/
theorem Surface.Circular.total_factorization (f : A ⟶ D)
    {ι : Paths → Type*} [∀ p, Fintype (ι p)]
    (b : ∀ p : Paths, Module.Basis (ι p) k (p.composite ⟶ f)) :
    let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite f).IsPerfPair :=
      fun p => S.strandPerfect k lin p.composite f
    ∑ p : Paths, Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin) p •
      (S.trace k lin A D).bubble (b p) = 𝟙 f := by
  let := LocallyFiniteSemisimple.finite (k := k) A D
  let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite f).IsPerfPair :=
    fun p => S.strandPerfect k lin p.composite f
  exact (S.trace k lin A D).sum_bubble (fun p : Paths => p.composite)
    (Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin))
    (LocallyFiniteSemisimple.semisimple (k := k) f) (S.radical k lin f f)
    (fun Z _ => c.factor_dimension k lin Z) b

/-- The same weights give a section of composition on the direct
sum of channels through all pairs of simple strands. This form is
independent of a basis. -/
theorem Surface.Circular.sew_factorization {f g : A ⟶ D} (u : f ⟶ g) :
    letI := LocallyFiniteSemisimple.finite (k := k) A D
    letI : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite g).IsPerfPair :=
      fun p => S.strandPerfect k lin p.composite g
    CyclicTrace.sew k f g (fun p : Paths => p.composite)
      ((S.trace k lin A D).splitChannels f g (fun p : Paths => p.composite)
        (Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin)) u) = u := by
  let := LocallyFiniteSemisimple.finite (k := k) A D
  let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite g).IsPerfPair :=
    fun p => S.strandPerfect k lin p.composite g
  exact (S.trace k lin A D).sew_splitChannels f g (fun p : Paths => p.composite)
    (Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin))
    (LocallyFiniteSemisimple.semisimple (k := k) g) (S.radical k lin g g)
    (fun Z _ => c.factor_dimension k lin Z) u

end CatLib.TwoCategory.StateSum
