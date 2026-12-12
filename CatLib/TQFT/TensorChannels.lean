module

public import CatLib.TQFT.Blocks

/-!
# Resolving either leg of a tensor product into simple channels

For `T ⟶ X ⊗ Y`, cut either the `X` leg or the `Y` leg. Bending the other leg
gives an ordinary factorization through simple objects. Only the external
vector-space factors change order, so the category needs no braiding.

Compare Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§§1.1 and 5.4, on semisimple factorization and the two pants decompositions
of the four-point sphere.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct DirectSum
namespace CatLib.ModularFunctor

variable (k : Type*) [Field k] {C : Type*} [Category* C]

section Representable

variable [Abelian C] [Linear k C] (split : IsSplit k C) {D : C}
    (ss : IsFiniteSemisimple D) (V : C → Type*) [∀ U, AddCommGroup (V U)]
    [∀ U, Module k (V U)] (adj : ∀ U, (D ⟶ U) ≃ₗ[k] V U) (X : C)

/-- Transport composition through simples along the representing equivalences
`Hom(D,U) ≃ₗ[k] V(U)`. Only the representing object `D` must be finite semisimple. -/
def representableChannels :
    (⨁ i : SimpleClass C, (i.rep ⟶ X) ⊗[k] V i.rep) ≃ₗ[k] V X :=
  DirectSum.congrLinearEquiv (fun i : SimpleClass C =>
    TensorProduct.comm k _ _ ≪≫ₗ
      TensorProduct.congr (adj i.rep).symm (LinearEquiv.refl k (i.rep ⟶ X))) ≪≫ₗ
    Semisimple.compositionEquiv k split ss X ≪≫ₗ adj X

/-- In a single channel, pull `g` back to `D ⟶ Sᵢ` and compose with `f`. -/
theorem representableChannels_lof (i : SimpleClass C) (f : i.rep ⟶ X) (g : V i.rep) :
    representableChannels k split ss V adj X
      (DirectSum.lof k _ (fun j : SimpleClass C => (j.rep ⟶ X) ⊗[k] V j.rep) i (f ⊗ₜ[k] g)) =
      adj X ((adj i.rep).symm g ≫ f) := by
  simp only [representableChannels, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  exact congrArg (adj X) (Semisimple.compositionEquiv_channel k split ss i ((adj i.rep).symm g) f)

end Representable

section Pure
variable [Abelian C] [Linear k C] [MonoidalCategory C] (X Y T : C) (i : SimpleClass C)

/-- Insert `f ⊗ g` into the `i`-channel on the left leg of `X ⊗ Y`. -/
def leftChannel (f : i.rep ⟶ X) (g : T ⟶ i.rep ⊗ Y) :
    ⨁ j : SimpleClass C, (j.rep ⟶ X) ⊗[k] (T ⟶ j.rep ⊗ Y) :=
  DirectSum.lof k _ (fun j : SimpleClass C =>
    (j.rep ⟶ X) ⊗[k] (T ⟶ j.rep ⊗ Y)) i (f ⊗ₜ[k] g)

/-- Insert `f ⊗ g` into the `i`-channel on the right leg of `X ⊗ Y`. -/
def rightChannel (f : i.rep ⟶ Y) (g : T ⟶ X ⊗ i.rep) :
    ⨁ j : SimpleClass C, (j.rep ⟶ Y) ⊗[k] (T ⟶ X ⊗ j.rep) :=
  DirectSum.lof k _ (fun j : SimpleClass C =>
    (j.rep ⟶ Y) ⊗[k] (T ⟶ X ⊗ j.rep)) i (f ⊗ₜ[k] g)

end Pure

variable [IsAlgClosed k] [FusionCategory k C] (X Y T : C)

/-- Resolving the left leg of `X ⊗ Y` uses the dual adjunction for `T ⊗ ᘁY`. -/
def leftChannels :
    (⨁ i : SimpleClass C, (i.rep ⟶ X) ⊗[k] (T ⟶ i.rep ⊗ Y)) ≃ₗ[k] (T ⟶ X ⊗ Y) :=
  representableChannels k (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple (k := k) _)
    (fun U => T ⟶ U ⊗ Y) (fun U => tensorRightHomLinearEquiv k T (ᘁY : C) Y U) X

/-- Resolving the right leg of `X ⊗ Y` uses the dual adjunction for `Xᘁ ⊗ T`. -/
def rightChannels :
    (⨁ i : SimpleClass C, (i.rep ⟶ Y) ⊗[k] (T ⟶ X ⊗ i.rep)) ≃ₗ[k] (T ⟶ X ⊗ Y) :=
  representableChannels k (split_of_isAlgClosed C k) (IsMultifusionCategory.semisimple (k := k) _)
    (fun U => T ⟶ X ⊗ U) (fun U => tensorLeftHomLinearEquiv k T X (Xᘁ : C) U) Y

@[simp] theorem leftChannels_leftChannel (i : SimpleClass C) (f : i.rep ⟶ X) (g : T ⟶ i.rep ⊗ Y) :
    leftChannels k X Y T (leftChannel k X Y T i f g) = g ≫ f ▷ Y := by
  rw [leftChannels, leftChannel, representableChannels_lof]
  change tensorRightHomEquiv T (ᘁY : C) Y X
    ((tensorRightHomEquiv T (ᘁY : C) Y i.rep).symm g ≫ f) = _
  rw [tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

@[simp] theorem rightChannels_rightChannel (i : SimpleClass C) (f : i.rep ⟶ Y) (g : T ⟶ X ⊗ i.rep) :
    rightChannels k X Y T (rightChannel k X Y T i f g) = g ≫ X ◁ f := by
  rw [rightChannels, rightChannel, representableChannels_lof]
  change tensorLeftHomEquiv T X (Xᘁ : C) Y
    ((tensorLeftHomEquiv T X (Xᘁ : C) i.rep).symm g ≫ f) = _
  rw [tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]

end CatLib.ModularFunctor
