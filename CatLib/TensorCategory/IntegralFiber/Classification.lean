/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:04:02 +08:00
-/
module

public import CatLib.TensorCategory.IntegralFiber.Reconstruction

/-! # Integral finite tensor categories up to tensor equivalence (EGNO 6.1.15) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe w

/-- A finite tensor category with integral simple dimensions. The choice of
covers used to compute these dimensions is immaterial by fpDim_congr. -/
structure IntegralTensorCategory (k : Type w) [Field k] [IsAlgClosed k] where
  C : Type (w + 1)
  [category : Category.{w} C]
  [finite : FiniteTensorCategory k C]
  integral : (SimpleProjectiveCovers.choose k C).IsIntegral k

namespace IntegralTensorCategory

attribute [instance] category finite
variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Equip an integral category with the quasi-fiber functor of (6.4). -/
def withFiber (P : IntegralTensorCategory k) : QuasiFiberTensorCategory k := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := P.C)
  let L := SimpleProjectiveCovers.choose k P.C
  exact QuasiFiberTensorCategory.ofQuasiFiber (L.integralQuasiFiber k P.integral)

/-- Conversely, take dimensions of the fibers at the simple objects. -/
def ofFiber (P : QuasiFiberTensorCategory k) : IntegralTensorCategory k := by
  letI := FiniteTensorCategory.ofExisting k P.C
  let L := SimpleProjectiveCovers.choose k P.C
  exact { C := P.C
          integral := (L.isIntegral_iff_exists_quasiFiber k).mpr ⟨P.F, ⟨P.J⟩⟩ }

instance : Setoid (IntegralTensorCategory k) := Setoid.comap withFiber inferInstance

/-- The equivalence relation asks only for a linear monoidal equivalence. -/
theorem equivalent_iff (P R : IntegralTensorCategory k) :
    P ≈ R ↔ ∃ e : P.C ≌ R.C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := Iff.rfl

abbrev Classes (k : Type w) [Field k] [IsAlgClosed k] :=
  Quotient (inferInstance : Setoid (IntegralTensorCategory k))

/-- Forgetting the auxiliary quasi-fiber functor is bijective on equivalence classes. -/
def forgetFiber (k : Type w) [Field k] [IsAlgClosed k] :
    QuasiFiberTensorCategory.Classes k ≃ Classes k where
  toFun := Quotient.map ofFiber (fun _ _ h => h)
  invFun := Quotient.map withFiber (fun _ _ h => h)
  left_inv := Quotient.ind fun P => Quotient.sound (show (ofFiber P).withFiber ≈ P from
    ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 P.C).Linear k),
      ⟨inferInstanceAs (𝟭 P.C).Monoidal⟩⟩)
  right_inv := Quotient.ind fun P => Quotient.sound (show ofFiber P.withFiber ≈ P from
    (equivalent_iff _ _).mpr ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 P.C).Linear k),
      ⟨inferInstanceAs (𝟭 P.C).Monoidal⟩⟩)

/-- EGNO 6.1.15. The forward map sends the class of H to that of Rep(H). -/
def classification (k : Type w) [Field k] [IsAlgClosed k] :
    FiniteQuasiHopfAlgebra.Classes k ≃ Classes k :=
  (QuasiFiberTensorCategory.classification k).symm.trans (forgetFiber k)

@[simp] theorem classification_mk (A : FiniteQuasiHopfAlgebra k) :
    classification k ⟦A⟧ = ⟦ofFiber A.representations⟧ := rfl

@[simp] theorem classification_symm_mk (P : IntegralTensorCategory k) :
    (classification k).symm ⟦P⟧ = ⟦P.withFiber.endQuasiHopfAlgebra⟧ := rfl

end IntegralTensorCategory
end CatLib
