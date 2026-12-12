module

public import CatLib.Models.GradedVec.InfiniteDihedral
public import CatLib.Models.GradedVec.SmallCenter
public import CatLib.TensorCategory.DeligneRigid

/-! # A counterexample to EGNO 8.6.3 without finiteness

The Deligne product in Definition 8.6.2 exists for the center of
finite-dimensional spaces graded by the infinite dihedral group. It is
itself a tensor category and its exterior functor is strong monoidal.
Nevertheless, the canonical central functor is not an equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory FusionCenter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An essentially small tensor category has a monoidal Deligne product
with every other such category over the same algebraically closed field.
The tensor structure is the one constructed in EGNO 4.6.1–2. -/
theorem exists_tensorDeligne.{u} (k : Type u) [Field k] [IsAlgClosed k]
    (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
    [TensorCategory k C] [TensorCategory k D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : TensorCategory k P)
      (T : DeligneTensorProduct.{u,u+1} k C D P), Nonempty T.tensor.obj.Monoidal := by
  obtain ⟨P, c, _, _, _, _, ⟨T⟩⟩ := exists_deligneTensorProduct.{u+1,u} k C D
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productRigid (split_of_isAlgClosed C k)
  let := T.productTensor (split_of_isAlgClosed C k)
  exact ⟨P, c, TensorCategory.ofExisting k P, T, ⟨T.productExteriorMonoidal⟩⟩

namespace GradedVec.InfiniteDihedral

variable (k : Type) [Field k] [IsAlgClosed k]

local notation "V" => GradedVec k (DihedralGroup 0)
local instance : TensorCategory k V := TensorCategory.ofExisting k _
attribute [local instance] TensorCategory.center

/-- The obstruction is nonvacuous. Here is a monoidal Deligne product
witnessing the failure of factorizability over every algebraically closed
field of characteristic different from two. -/
theorem exists_nonfactorizable_center (h : ringChar k ≠ 2) :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : TensorCategory k P)
      (T : DeligneTensorProduct.{0,1} k (Center V) (Center V) P),
      Nonempty T.tensor.obj.Monoidal ∧ ¬ IsFactorizable k (Center V) T := by
  let := GradedVec.essentiallySmall k (DihedralGroup 0)
  let := essentiallySmall_center V
  obtain ⟨P, c, t, T, m⟩ := exists_tensorDeligne k (Center V) (Center V)
  exact ⟨P, c, t, T, m, not_factorizable k h T⟩

end GradedVec.InfiniteDihedral
end CatLib
