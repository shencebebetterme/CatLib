/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:20:56 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeADimension
public import CatLib.Modular.WZW.TypeBClosure
public import CatLib.Modular.WZW.TypeCClosure
public import CatLib.Modular.WZW.TypeDClosure
public import CatLib.Modular.WZW.TypeE6Closure
public import CatLib.Modular.WZW.TypeE7Closure
public import CatLib.Modular.WZW.TypeE8Final
public import CatLib.Modular.WZW.TypeFClosure
public import CatLib.Modular.WZW.TypeGClosure

/-! # Quantum-group WZW categories for every simple Dynkin type

Tensor closure in the trace quotient and the Weyl dimension formula
are proved separately in each family. Orthogonality then determines
the characters on the whole alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
set_option backward.isDefEq.respectTransparency false

/-- Every simple summand of a tensor product of two surviving alcove
simples is again labelled by an alcove weight. -/
theorem survivingClosed (t : DynkinType) (k : ℕ) : (t.longestAction k).SurvivingClosed := by
  cases t with
  | A _ hn => exact TypeA.closed hn k
  | B _ hn => exact TypeB.closed hn k
  | C _ hn => exact TypeC.closed hn k
  | D _ hn => exact TypeD.closed hn k
  | E₆ => exact TypeE6.closed k
  | E₇ => exact TypeE7.closed k
  | E₈ => exact TypeE8.closed k
  | F₄ => exact TypeF.closed k
  | G₂ => exact TypeG.closed k

/-- The pivotal dimension of each alcove module is the Weyl sine product. -/
theorem quantum_dimension (t : DynkinType) {k : ℕ} (h : t.LongestAction k) (a : Weight t k) :
    h.dimension a = (a.qdim : ℂ) := by
  cases t with
  | A _ hn => exact TypeA.dimension hn h a
  | B _ hn => exact TypeB.dimension hn h a
  | C _ hn => exact TypeC.dimension hn h a
  | D _ hn => exact TypeD.dimension hn h a
  | E₆ => exact TypeE6.dimension h a
  | E₇ => exact TypeE7.dimension h a
  | E₈ => exact TypeE8.dimension h a
  | F₄ => exact TypeF.dimension h a
  | G₂ => exact TypeG.dimension h a

/-- The characters of the actual simple modules agree with the Weyl
characters at every alcove point. -/
theorem characters (t : DynkinType) {k : ℕ} (a : Weight t k) : a.HasAlcoveCharacter :=
  (t.survivingClosed k).characters (t.quantum_dimension _) a

/-- The full subcategory of the trace quotient supported on the alcove
is modular at every nonnegative level. -/
@[instance_reducible] def modular (t : DynkinType) (k : ℕ) :
    ModularTensorCategory ℂ (t.survivingClosed k).Supported :=
  (t.survivingClosed k).modular

/-- Every Verlinde coefficient is a nonnegative integer. -/
theorem verlinde_nat (t : DynkinType) (k : ℕ) (a b c : Weight t k) :
    ∃ n : ℕ, t.verlinde k a b c = (n : ℂ) :=
  ⟨_, (t.survivingClosed k).alcove_verlinde_finrank (t.quantum_dimension _) a b c⟩

end CatLib.WZW.DynkinType
