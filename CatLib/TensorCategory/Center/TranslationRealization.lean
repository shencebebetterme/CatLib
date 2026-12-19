/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:20:11 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaComparison

/-! # Surjectivity of center transport in the exact module presentation -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    (E : LinearBraidedEquivalence k (Center C) (Center B))
set_option backward.isDefEq.respectTransparency false

/-- Davydov–Nikshych, Theorem 4.1, realization direction. For arbitrary
finite tensor categories, the given braided equivalence is realized on
an exact indecomposable module. The right translations are equivalent
to the full module dual. The comparison includes both action equations
and the tensor equation, with no balancing or semisimplicity assumption. -/
theorem realize_translation :
    ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M k)
      (_ : FiniteAbelianCategory k M) (_ : IsExactModuleAction C M)
      (_ : IsIndecomposableModuleCategory k C M)
      (e : MoritaDualEquivalence (C := C) (D := B) k M),
      letI := e.rightAction
      letI := e.bimoduleCategory
      Nonempty (CentralTranslationComparison M (E.equiv.functor ⋙ CenterOpposite.functor B)) := by
  obtain ⟨M,c,a,l,b,lin,fin,ex,ind,hf,P,p,ep,add,lp,w⟩ := realize E.symm
  let : P.asEquivalence.functor.Monoidal := p
  let : P.asEquivalence.functor.Additive := add
  let : P.asEquivalence.functor.Linear k := lp
  obtain ⟨e,t⟩ := recover_action E hf P.asEquivalence w
  exact ⟨M,c,a,l,b,lin,fin,ex,ind,e,e.translation_of_comparison t⟩

end CatLib.CentralEnd
