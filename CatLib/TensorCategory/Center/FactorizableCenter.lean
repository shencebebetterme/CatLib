/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:59:18 +08:00
-/
module

public import CatLib.TensorCategory.Center.RegularFactorization
public import CatLib.TensorCategory.Center.FiniteProducts
public import CatLib.TensorCategory.Module.RegularDeligneAction

/-! # The center of a finite tensor category is factorizable (EGNO 8.6.3)

Use the regular action of the enveloping tensor category on the original
category. EGNO 7.13.8 and 8.5.3 compare the center of the enveloping
category with the double center. On exterior objects this comparison is
the canonical functor of 8.6.2. Both auxiliary Deligne products and the
action are constructed here, in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalOpposite
open InternalHochschild InternalHochschild.RegularEnvelopingAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C]

/-- EGNO Proposition 8.6.3. For every presentation of the Deligne product
of the center with its reverse, the canonical factorization functor is an
equivalence. The two braidings have the same underlying abelian category. -/
theorem isFactorizable_center {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (A : DeligneTensorProduct.{u,u+1} k (Center C) (Center C) P) :
    letI := CentralEnd.finiteTensor k C
    IsFactorizable k (Center C) A := by
  let := CentralEnd.finiteTensor k C
  let := FiniteTensorCategory.reverseTensor k C
  let := CentralEnd.finiteTensor k Cᴹᵒᵖ
  obtain ⟨E, cE, fE, T, ⟨mT⟩⟩ := exists_finiteTensorDeligne k C Cᴹᵒᵖ
  obtain ⟨Q, cQ, fQ, S, ⟨mS⟩⟩ := exists_finiteTensorDeligne k (Center C) (Center Cᴹᵒᵖ)
  let := deligneAction T
  have := deligneLinearModule T
  let r := deligneRegularEnvelopingAction T
  exact (isFactorizable_iff k (Center C) A (orderedProduct S)).mpr
    (isFactorizable_orderedProduct T r S)

/-- In particular, a finite monoidal model and the factorization
equivalence exist without any input beyond the finite tensor category. -/
theorem exists_factorizable_center :
    letI := CentralEnd.finiteTensor k C
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : FiniteTensorCategory k P)
      (A : DeligneTensorProduct.{u,u+1} k (Center C) (Center C) P),
      Nonempty A.tensor.obj.Monoidal ∧ IsFactorizable k (Center C) A := by
  let := CentralEnd.finiteTensor k C
  obtain ⟨P, c, f, A, h⟩ := exists_finiteTensorDeligne k (Center C) (Center C)
  exact ⟨P, c, f, A, h, isFactorizable_center k C A⟩

end CatLib.FusionCenter
