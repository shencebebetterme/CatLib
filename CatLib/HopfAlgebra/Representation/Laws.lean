/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lemmas on representations of bialgebras and Hopf algebras: homomorphisms, direct sums, tensor
products, the trivial representation and duals, and the behaviour of the quantum trace under
these constructions.
-/
public import CatLib.HopfAlgebra.Representation.Properties
public import CatLib.HopfAlgebra.QuantumTrace.Laws
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section
/-! # Representations of bialgebras and Hopf algebras: first properties -/

open HopfAlgebra
open scoped TensorProduct Coalgebra

namespace Hopf

section Algebra

variable {R A V W X : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]

/-- The direct sum of two representations of an algebra: `a` acts on `V × W` by `ρ a` on the
first summand and `σ a` on the second. -/
def prodRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    A →ₐ[R] Module.End R (V × W) :=
  (LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)

/-- The direct sum of representations acts componentwise. -/
@[simp]
theorem prodRep_apply (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    prodRep ρ σ a = (ρ a).prodMap (σ a) := rfl

/-- The identity is a homomorphism of representations. -/
theorem IsRepHom.id (ρ : A →ₐ[R] Module.End R V) : IsRepHom ρ ρ LinearMap.id := fun _ => rfl

/-- Homomorphisms of representations compose. -/
theorem IsRepHom.comp {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {τ : A →ₐ[R] Module.End R X} {f : V →ₗ[R] W} {h : W →ₗ[R] X}
    (hh : IsRepHom σ τ h) (hf : IsRepHom ρ σ f) : IsRepHom ρ τ (h ∘ₗ f) := fun a => by
  rw [LinearMap.comp_assoc, hf a, ← LinearMap.comp_assoc, hh a, LinearMap.comp_assoc]

/-- A homomorphism of representations commutes with the action, elementwise. -/
theorem IsRepHom.apply {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsRepHom ρ σ f) (a : A) (v : V) : f (ρ a v) = σ a (f v) :=
  LinearMap.congr_fun (hf a) v

/-- The inverse of a bijective homomorphism of representations is a homomorphism. -/
theorem IsRepHom.symm {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {e : V ≃ₗ[R] W} (he : IsRepHom ρ σ e.toLinearMap) : IsRepHom σ ρ e.symm.toLinearMap := by
  intro a
  ext w
  apply e.injective
  have := he.apply a (e.symm w)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  simp [this]

/-- A linear map is a homomorphism of representations as soon as it commutes with the action
of a set of generators of the algebra. -/
theorem isRepHom_of_adjoin_eq_top {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ a ∈ s, f ∘ₗ ρ a = σ a ∘ₗ f) : IsRepHom ρ σ f := by
  intro a
  have ha : a ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

/-- The first inclusion into a direct sum is a homomorphism of representations. -/
theorem isRepHom_inl (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom ρ (prodRep ρ σ) (LinearMap.inl R V W) := fun a => by
  ext v <;> simp

/-- The second inclusion into a direct sum is a homomorphism of representations. -/
theorem isRepHom_inr (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom σ (prodRep ρ σ) (LinearMap.inr R V W) := fun a => by
  ext v <;> simp

/-- The first projection of a direct sum is a homomorphism of representations. -/
theorem isRepHom_fst (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom (prodRep ρ σ) ρ (LinearMap.fst R V W) := fun a => by
  ext v <;> simp

/-- The second projection of a direct sum is a homomorphism of representations. -/
theorem isRepHom_snd (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom (prodRep ρ σ) σ (LinearMap.snd R V W) := fun a => by
  ext v <;> simp

end Algebra

section Bialgebra

variable {R A V W X : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]

/-- In the trivial representation `a` acts as multiplication by `ε a`. -/
@[simp]
theorem trivialRep_apply (a : A) (r : R) :
    trivialRep R A a r = Coalgebra.counit (R := R) a * r := rfl

/-- The action on a tensor product is the image of the coproduct. -/
theorem tensorRep_apply (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    tensorRep ρ σ a = Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (Coalgebra.comul a)) := rfl

/-- The action on a tensor product as a sum over a representation `∑ a₁ ⊗ a₂` of the
coproduct. -/
theorem tensorRep_eq_sum (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    tensorRep ρ σ a =
      ∑ i ∈ (ℛ R a).index, TensorProduct.map (ρ ((ℛ R a).left i)) (σ ((ℛ R a).right i)) := by
  rw [tensorRep_apply]
  conv_lhs => rw [← (ℛ R a).eq]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- A group-like element acts on a tensor product diagonally. -/
theorem tensorRep_of_isGroupLikeElem (ρ : A →ₐ[R] Module.End R V)
    (σ : A →ₐ[R] Module.End R W) {g : A} (hg : IsGroupLikeElem R g) :
    tensorRep ρ σ g = TensorProduct.map (ρ g) (σ g) := by
  rw [tensorRep_apply, hg.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  rfl

/-- On a tensor product, an element with `Δ x = x ⊗ g + 1 ⊗ x` acts as `x ⊗ g + 1 ⊗ x`. -/
theorem tensorRep_of_comul_eq (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g x : A} (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    tensorRep ρ σ x = TensorProduct.map (ρ x) (σ g) + TensorProduct.map LinearMap.id (σ x) := by
  rw [tensorRep_apply, hx, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, map_one]
  rfl

end Bialgebra

section ExtTensor

variable {R B C V W : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The external tensor product of representations: the action of a tensor product `B ⊗ C` of
algebras on `V ⊗ W` built from actions of `B` on `V` and of `C` on `W`, with `b ⊗ c` acting as
`β b ⊗ γ c`. -/
noncomputable def extTensorRep (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W) :
    B ⊗[R] C →ₐ[R] Module.End R (V ⊗[R] W) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := W)).comp
    (Algebra.TensorProduct.map β γ)

/-- The external tensor product of representations on pure tensors. -/
@[simp]
theorem extTensorRep_tmul (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W) (b : B)
    (c : C) :
    extTensorRep β γ (b ⊗ₜ[R] c) = TensorProduct.map (β b) (γ c) := rfl

end ExtTensor

section Bialgebra

variable {R A V W X V' W' : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]
  [AddCommMonoid V'] [Module R V'] [AddCommMonoid W'] [Module R W']

/-- The tensor product representation is the external tensor product evaluated at the
coproduct. -/
theorem tensorRep_eq_extTensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (a : A) :
    tensorRep ρ σ a = extTensorRep ρ σ (Coalgebra.comul a) := rfl

/-- The tensor product of two homomorphisms of representations is a homomorphism of the tensor
product representations. -/
theorem IsRepHom.tensor {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {ρ' : A →ₐ[R] Module.End R V'} {σ' : A →ₐ[R] Module.End R W'}
    {f : V →ₗ[R] V'} {h : W →ₗ[R] W'} (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) :
    IsRepHom (tensorRep ρ σ) (tensorRep ρ' σ') (TensorProduct.map f h) := by
  have key : ∀ t : A ⊗[R] A,
      TensorProduct.map f h ∘ₗ extTensorRep ρ σ t =
        extTensorRep ρ' σ' t ∘ₗ TensorProduct.map f h := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [extTensorRep_tmul, extTensorRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
        hf a, hh b]
    | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  exact key _

/-- The associativity isomorphism `(V ⊗ W) ⊗ X ≃ V ⊗ (W ⊗ X)` is a homomorphism of
representations: the tensor product of representations is associative, by coassociativity. -/
theorem isRepHom_assoc (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (τ : A →ₐ[R] Module.End R X) :
    IsRepHom (tensorRep (tensorRep ρ σ) τ) (tensorRep ρ (tensorRep σ τ))
      (TensorProduct.assoc R V W X).toLinearMap := by
  -- the two threefold actions agree up to reassociation
  have key : ∀ t : (A ⊗[R] A) ⊗[R] A,
      (TensorProduct.assoc R V W X).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ t =
        extTensorRep ρ (extTensorRep σ τ) (TensorProduct.assoc R A A A t) ∘ₗ
          (TensorProduct.assoc R V W X).toLinearMap := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u c =>
      induction u using TensorProduct.inductionOn with
      | tmul a b =>
        ext v w x
        simp
      | add u u' hu hu' =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
          LinearMap.add_comp, hu, hu']
    | add s t hs ht =>
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  have h1 : ∀ s : A ⊗[R] A, extTensorRep (tensorRep ρ σ) τ s =
      extTensorRep (extTensorRep ρ σ) τ ((Coalgebra.comul (R := R) (A := A)).rTensor A s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b => simp [tensorRep_eq_extTensorRep]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h2 : ∀ s : A ⊗[R] A, extTensorRep ρ (tensorRep σ τ) s =
      extTensorRep ρ (extTensorRep σ τ) ((Coalgebra.comul (R := R) (A := A)).lTensor A s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b => simp [tensorRep_eq_extTensorRep]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, tensorRep_eq_extTensorRep, h1, h2, key, Coalgebra.coassoc_apply]

/-- The left unit isomorphism `R ⊗ V ≃ V` is a homomorphism of representations: the trivial
representation is a left unit for the tensor product. -/
theorem isRepHom_lid (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep (trivialRep R A) ρ) ρ (TensorProduct.lid R V).toLinearMap := by
  have key : ∀ s : A ⊗[R] A,
      (TensorProduct.lid R V).toLinearMap ∘ₗ extTensorRep (trivialRep R A) ρ s =
        ρ (TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A s)) ∘ₗ
          (TensorProduct.lid R V).toLinearMap := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      ext v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, Coalgebra.rTensor_counit_comul]
  simp

/-- The right unit isomorphism `V ⊗ R ≃ V` is a homomorphism of representations: the trivial
representation is a right unit for the tensor product. -/
theorem isRepHom_rid (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep ρ (trivialRep R A)) ρ (TensorProduct.rid R V).toLinearMap := by
  have key : ∀ s : A ⊗[R] A,
      (TensorProduct.rid R V).toLinearMap ∘ₗ extTensorRep ρ (trivialRep R A) s =
        ρ (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := A)).lTensor A s)) ∘ₗ
          (TensorProduct.rid R V).toLinearMap := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      ext v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, Coalgebra.lTensor_counit_comul]
  simp

end Bialgebra

section Dual

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- In the dual representation `a` sends a functional `φ` to `φ ∘ ρ (S a)`. -/
@[simp]
theorem dualRep_apply (ρ : A →ₐ[R] Module.End R V) (a : A) (φ : Module.Dual R V) :
    dualRep ρ a φ = φ ∘ₗ ρ (antipode R a) := rfl

/-- In the dual representation, `(a • φ) v = φ (S a • v)`. -/
theorem dualRep_apply_apply (ρ : A →ₐ[R] Module.End R V) (a : A) (φ : Module.Dual R V) (v : V) :
    dualRep ρ a φ v = φ (ρ (antipode R a) v) := rfl

/-- The evaluation `V* ⊗ V → R`, `φ ⊗ v ↦ φ v`, is a homomorphism from the tensor product of the
dual representation with the representation to the trivial representation. -/
theorem isRepHom_contractLeft (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep (dualRep ρ) ρ) (trivialRep R A) (contractLeft R V) := by
  have key : ∀ s : A ⊗[R] A,
      contractLeft R V ∘ₗ extTensorRep (dualRep ρ) ρ s =
        contractLeft R V ∘ₗ
          (ρ (LinearMap.mul' R A ((antipode R).rTensor A s))).lTensor (Module.Dual R V) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      ext φ v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.lTensor_add,
        LinearMap.comp_add, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, mul_antipode_rTensor_comul_apply]
  ext φ v
  simp [Algebra.algebraMap_eq_smul_one]

/-- For a pivotal element `g`, the map `V → V**` sending `v` to the evaluation at `g • v` is a
homomorphism from a representation to its double dual. -/
theorem IsPivotalElem.isRepHom_dualEval {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom ρ (dualRep (dualRep ρ)) (Module.Dual.eval R V ∘ₗ ρ g) := by
  intro a
  ext v φ
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.Dual.eval_apply, dualRep_apply]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    hg.antipode_antipode_mul]

end Dual

section Dim

variable {R A V W : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The quantum trace at `g` of an endomorphism of the trivial representation is `ε g` times its
value at `1`. -/
theorem quantumTrace_trivialRep (g : A) (f : Module.End R R) :
    quantumTraceB (trivialRep R A) g f = Coalgebra.counit (R := R) g * f 1 := by
  rw [quantumTrace_def]
  have : trivialRep R A g ∘ₗ f =
      (LinearMap.id : R →ₗ[R] R).smulRight (Coalgebra.counit (R := R) g * f 1) := by
    ext
    simp
  rw [this, LinearMap.trace_smulRight]
  simp

end Dim

/-! ### Spherical elements -/

end Hopf
