/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Grothendieck.Fusion.
-/
module
public import CatLib.FusionRing.PerronFrobenius.ZPlusRing.Properties
public import CatLib.TensorCategory.Grothendieck.Fusion
public import CatLib.TensorCategory.SimpleClass.Properties

@[expose] public section
open CatLib
section

/-! # The classes of the simple objects form a basis of the Grothendieck ring -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]

include k

/-- In a semisimple multitensor category, the Grothendieck ring has a basis over `ℤ` whose set
of members is the set of classes of simple objects. -/
theorem exists_basis_range_eq_simpleClasses :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), Set.range b = simpleClasses C := by
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  refine ⟨b, ?_⟩
  rw [simpleClasses_eq_range (C := C)]
  exact congrArg Set.range (funext hb)

end CatLib.GrothendieckRing

end

section

/-! # Frobenius–Perron dimensions in a fusion category -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

include k

/-- **Integrality.** In a fusion category, `FPdim X` is an algebraic integer. -/
theorem isIntegral_perronEigenvalue_mk (X : C) :
    IsIntegral ℤ (perronEigenvalue (of X : GrothendieckRing C)) := by
  obtain ⟨b, -, hb, hZ, hT⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  obtain ⟨i, -⟩ := exists_eq_one_of_isFusion k b hb
  have : Nonempty (SimpleClass C) := ⟨i⟩
  rw [perronEigenvalue_mk_eq_FPdim k b hb]
  exact isIntegral_FPdim b hZ hT _

/-! ### Objects of dimension one -/

end CatLib.GrothendieckRing

end
