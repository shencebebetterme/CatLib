/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Morita.Algebra
public import CatLib.TensorCategory.Module.Finite
public import CatLib.FusionCategory.Morita.TwoSided

@[expose] public section
universe w u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

namespace CategoryTheory

namespace MoritaAlg

variable {K : Type u} [Field K]

/-- The embedding `Alg_K ↪ Cat_K` on objects: an algebra `A` goes to the category of left
`A`-modules (an object of `MoritaAlg K` is an `A : AlgCat K`).
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
abbrev leftModuleCat (A : AlgCat.{u} K) : Type (u + 1) :=
  ModuleCat.{u} A

/-- The category of left `A`-modules is `K`-linear, through `algebraMap K A`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance leftModuleCat.linear (A : AlgCat.{u} K) : Linear K (leftModuleCat A) :=
  ModuleCat.Algebra.instLinear

variable (K) in
/-- Algebras `A`, `B` are *Morita equivalent* if they are equivalent objects of the Morita
2-category `Alg_K`: there are bimodules `M : A ⟶ B`, `N : B ⟶ A` with `A ≅ M ⊗_B N` and
`N ⊗_A M ≅ B` as bimodules.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §7.3.2, footnote 19.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.4, prose.
Catalogue: qt-def-morita-equivalence-2. -/
def MoritaEquivalent (A B : MoritaAlg K) : Prop :=
  Bicategory.Equivalent (MoritaAlg K) A B

end MoritaAlg

section Embedding

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

noncomputable section

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- The balancing submodule of `M ⊗_K N`, spanned by `(m · b) ⊗ n - m ⊗ (b • n)`, for a 1-cell
`f : A ⟶ B` (an `(A, B)`-bimodule `M`) and a left `B`-module `N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def balancingSubmodule (f : of A ⟶ of B) (N : leftModuleCat B) :
    Submodule K (f.hom.X ⊗[K] N) :=
  Submodule.span K {t | ∃ (x : f.hom.X) (b : B) (n : N),
    t = f.hom.actRight.hom (x ⊗ₜ[K] b) ⊗ₜ[K] n - x ⊗ₜ[K] (b • n)}

/-- `M ⊗_B N`, the quotient of `M ⊗_K N` by the balancing submodule.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def RelTensor (f : of A ⟶ of B) (N : leftModuleCat B) : Type u :=
  (f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N

/-- The additive group of `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) (N : leftModuleCat B) : AddCommGroup (RelTensor f N) :=
  inferInstanceAs (AddCommGroup ((f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N))

/-- The `K`-module `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) (N : leftModuleCat B) : Module K (RelTensor f N) :=
  inferInstanceAs (Module K ((f.hom.X ⊗[K] N) ⧸ balancingSubmodule f N))

/-- The projection `M ⊗_K N → M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def RelTensor.mk (f : of A ⟶ of B) (N : leftModuleCat B) : f.hom.X ⊗[K] N →ₗ[K] RelTensor f N :=
  Submodule.mkQ _

/-- The left action `(a, x) ↦ a · x` of `A` on the bimodule `M`, as a `K`-bilinear map.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def actLeftBil (f : of A ⟶ of B) : A →ₗ[K] f.hom.X →ₗ[K] f.hom.X :=
  (TensorProduct.mk K A f.hom.X).compr₂ f.hom.actLeft.hom

/-- The action `a ⊗ id` of `a ∈ A` on `M ⊗_K N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftActTensor (f : of A ⟶ of B) (N : leftModuleCat B) (a : A) :
    f.hom.X ⊗[K] N →ₗ[K] f.hom.X ⊗[K] N :=
  TensorProduct.map (actLeftBil f a) LinearMap.id

/-- The action of `A` on `M ⊗_B N` through `M`, as a ring map to `K`-linear endomorphisms.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def actionHom (f : of A ⟶ of B) (N : leftModuleCat B) :
    A →+* Module.End K (RelTensor f N) where
  toFun a := Submodule.mapQ _ _ (leftActTensor f N a) (by
    have hcomm : ∀ (x : f.hom.X) (b : B), f.hom.actRight.hom (actLeftBil f a x ⊗ₜ[K] b) =
        actLeftBil f a (f.hom.actRight.hom (x ⊗ₜ[K] b)) := fun x b =>
      congrArg (fun φ => φ.hom ((a ⊗ₜ[K] x) ⊗ₜ[K] b)) f.hom.middle_assoc
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨actLeftBil f a x, b, n, ?_⟩
    simp only [leftActTensor, map_sub, TensorProduct.map_tmul, LinearMap.id_apply, hcomm])
  map_one' := by
    have hone : actLeftBil f 1 = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
      change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
      rw [map_one, one_smul] at h
      exact h
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N 1 (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (x ⊗ₜ[K] n) : RelTensor f N)
    simp only [leftActTensor, hone, TensorProduct.map_tmul, LinearMap.id_apply]
  map_mul' a a' := by
    have hmul : actLeftBil f (a * a') = actLeftBil f a ∘ₗ actLeftBil f a' :=
      LinearMap.ext fun x => congrArg (fun φ => φ.hom ((a ⊗ₜ[K] a') ⊗ₜ[K] x)) f.hom.left_assoc
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N (a * a') (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (leftActTensor f N a (leftActTensor f N a' (x ⊗ₜ[K] n))) :
        RelTensor f N)
    simp only [leftActTensor, hmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.comp_apply]
  map_zero' := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N 0 (x ⊗ₜ[K] n)) = (0 : RelTensor f N)
    simp only [leftActTensor, map_zero, TensorProduct.map_tmul, LinearMap.zero_apply,
      TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]
    rfl
  map_add' a a' := by
    refine Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => ?_)
    change Submodule.Quotient.mk (leftActTensor f N (a + a') (x ⊗ₜ[K] n)) =
      (Submodule.Quotient.mk (leftActTensor f N a (x ⊗ₜ[K] n)) +
        Submodule.Quotient.mk (leftActTensor f N a' (x ⊗ₜ[K] n)) : RelTensor f N)
    simp only [leftActTensor, map_add, TensorProduct.map_tmul, LinearMap.add_apply,
      LinearMap.id_apply, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
    rfl

/-- The left `A`-module `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
noncomputable instance (f : of A ⟶ of B) (N : leftModuleCat B) : Module A (RelTensor f N) :=
  Module.compHom _ (actionHom f N)

/-- An `A`-linear map out of `M ⊗_B N` from a `K`-linear map commuting with the actions.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def mkALinear {f f' : of A ⟶ of B} {N N' : leftModuleCat B}
    (φ : RelTensor f N →ₗ[K] RelTensor f' N')
    (hφ : ∀ a x n, φ (RelTensor.mk f N (actLeftBil f a x ⊗ₜ[K] n)) =
      a • φ (RelTensor.mk f N (x ⊗ₜ[K] n))) : RelTensor f N →ₗ[A] RelTensor f' N' where
  toFun := φ
  map_add' := φ.map_add
  map_smul' a q := by
    have : φ ∘ₗ actionHom f N a = actionHom f' N' a ∘ₗ φ :=
      Submodule.linearMap_qext _ (TensorProduct.ext' fun x n => hφ a x n)
    exact LinearMap.congr_fun this q

/-- `id ⊗ g : M ⊗_B N → M ⊗_B N'` for a `B`-linear `g`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
noncomputable def relTensorMap (f : of A ⟶ of B) {N N' : leftModuleCat B} (g : N ⟶ N') :
    RelTensor f N →ₗ[K] RelTensor f N' :=
  Submodule.mapQ _ _ (TensorProduct.map LinearMap.id (g.hom.restrictScalars K)) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨x, b, g n, ?_⟩
    simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.restrictScalars_apply, map_smul])

/-- `η ⊗ id : M ⊗_B N → M' ⊗_B N` for a bimodule map `η : M ⟶ M'`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def relTensorMap₂ {f f' : of A ⟶ of B} (η : f ⟶ f') (N : leftModuleCat B) :
    RelTensor f N →ₗ[K] RelTensor f' N :=
  Submodule.mapQ _ _ (TensorProduct.map η.hom.hom.hom LinearMap.id) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, b, n, rfl⟩
    refine Submodule.subset_span ⟨η.hom.hom x, b, n, ?_⟩
    have h : η.hom.hom (f.hom.actRight.hom (x ⊗ₜ[K] b)) =
        f'.hom.actRight.hom (η.hom.hom x ⊗ₜ[K] b) :=
      congrArg (fun φ => φ.hom (x ⊗ₜ[K] b)) η.hom.right_act_hom
    simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [← h])

end MoritaAlg

end

end Embedding

section FunctorDual

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- The evaluation `(m, f) ↦ f m`, `M ⥤ Fun_C(M, N) ⥤ N`; for `N = C` it is the `D`-balanced
functor inducing the counit `ε₁ : M ⊠_D Fun_C(M, C) → C`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[simps!]
def LeftModuleFunctor.evaluation [MonoidalLeftAction C M] [MonoidalLeftAction C N] :
    M ⥤ LeftModuleFunctor k C M N ⥤ N :=
  ((LeftModuleFunctor.objects k C M N).ι ⋙ CatLib.ModuleFunctor.forget).flip

end FunctorDual

section EmbeddingPlumbing

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- `actLeftBil f a x = a · x`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem actLeftBil_apply (f : of A ⟶ of B) (a : A) (x : f.hom.X) :
    actLeftBil f a x = f.hom.actLeft.hom (a ⊗ₜ[K] x) :=
  rfl

/-- `a • [x ⊗ n] = [(a · x) ⊗ n]` in `M ⊗_B N`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem smul_mk (f : of A ⟶ of B) (N : leftModuleCat B) (a : A) (x : f.hom.X) (n : N) :
    a • RelTensor.mk f N (x ⊗ₜ[K] n) =
      RelTensor.mk f N (actLeftBil f a x ⊗ₜ[K] n) :=
  rfl

/-- `K`-linear maps out of `M ⊗_B N` agree if they agree on the classes `[x ⊗ n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem RelTensor.hom_ext {f : of A ⟶ of B} {N : leftModuleCat B} {P : Type*} [AddCommGroup P]
    [Module K P] {φ ψ : RelTensor f N →ₗ[K] P}
    (h : ∀ x n, φ (RelTensor.mk f N (x ⊗ₜ[K] n)) = ψ (RelTensor.mk f N (x ⊗ₜ[K] n))) : φ = ψ :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

/-- `(id ⊗ g) [x ⊗ n] = [x ⊗ g n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem relTensorMap_mk (f : of A ⟶ of B) {N N' : leftModuleCat B} (g : N ⟶ N') (x : f.hom.X)
    (n : N) : relTensorMap f g (RelTensor.mk f N (x ⊗ₜ[K] n)) = RelTensor.mk f N' (x ⊗ₜ[K] g n) :=
  rfl

/-- `(η ⊗ id) [x ⊗ n] = [η x ⊗ n]`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
theorem relTensorMap₂_mk {f f' : of A ⟶ of B} (η : f ⟶ f') (N : leftModuleCat B) (x : f.hom.X)
    (n : N) : relTensorMap₂ η N (RelTensor.mk f N (x ⊗ₜ[K] n)) =
      RelTensor.mk f' N (η.hom.hom x ⊗ₜ[K] n) :=
  rfl

end MoritaAlg

end EmbeddingPlumbing

section FunctorDualPlumbing

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

/-- Morphisms of `Fun_C(M, N)` are determined by their underlying natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[ext]
theorem LeftModuleFunctor.hom_ext [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    {F G : LeftModuleFunctor k C M N} {α β : F ⟶ G} (h : α.hom.hom = β.hom.hom) : α = β :=
  ObjectProperty.hom_ext _ (CatLib.ModuleFunctor.Hom.ext h)

end FunctorDualPlumbing

section EmbeddingFunctor

open TensorProduct
open scoped ModuleCat.Algebra

attribute [local instance] Bimod.monBicategory

noncomputable section

namespace MoritaAlg

variable {K : Type u} [Field K] {A B : AlgCat.{u} K}

/-- The embedding `Alg_K ↪ Cat_K` on 1-cells: an `(A, B)`-bimodule `M` goes to
`M ⊗_B − : B-Mod ⥤ A-Mod`. Direction against Freed: his 1-morphism `A₀ → A₁` is an
`(A₁, A₀)`-bimodule, so the 1-cell `M : A ⟶ B` of `MoritaAlg K` is his 1-morphism `B → A`, and
the functor `A₀-Mod → A₁-Mod` of his convention (he prints the embedding on objects only) is here
`B-Mod ⥤ A-Mod`: read on `MoritaAlg K` the assignment reverses 1-cells. Not claimed here: the
compositor `M ⊗_B (N ⊗_C −) ≅ (M ⊗_B N) ⊗_C −`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftModuleCatMap (f : of A ⟶ of B) : leftModuleCat B ⥤ leftModuleCat A where
  obj N := ModuleCat.of A (RelTensor f N)
  map g := ModuleCat.ofHom (mkALinear (relTensorMap f g) fun _ _ _ => rfl)
  map_id N := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (𝟙 N)) (ψ := LinearMap.id) fun _ _ => rfl) q)
  map_comp g g' := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (g ≫ g'))
      (ψ := relTensorMap f g' ∘ₗ relTensorMap f g) fun _ _ => rfl) q)

/-- `M ⊗_B −` is additive.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) : (leftModuleCatMap f).Additive where
  map_add {N N' g g'} := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap f (g + g'))
      (ψ := relTensorMap f g + relTensorMap f g') fun x n => by
        simp only [relTensorMap_mk, LinearMap.add_apply, ModuleCat.hom_add,
          TensorProduct.tmul_add, map_add]) q)

/-- `M ⊗_B −` is `K`-linear.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
instance (f : of A ⟶ of B) : (leftModuleCatMap f).Linear K where
  map_smul {N N'} g r := by
    have hone : actLeftBil f 1 = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      have h := congrArg (fun φ => φ.hom ((1 : K) ⊗ₜ[K] x)) f.hom.one_actLeft
      change f.hom.actLeft.hom (algebraMap K A 1 ⊗ₜ[K] x) = (1 : K) • x at h
      rw [map_one, one_smul] at h
      exact h
    have halg : actLeftBil f (algebraMap K A r) = r • LinearMap.id := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hone]
    exact ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
      (RelTensor.hom_ext (φ := relTensorMap f (r • g))
        (ψ := actionHom f N' (algebraMap K A r) ∘ₗ relTensorMap f g) fun x n => by
          change RelTensor.mk f N' (x ⊗ₜ[K] (r • g n)) =
            RelTensor.mk f N' (actLeftBil f (algebraMap K A r) x ⊗ₜ[K] g n)
          rw [halg, LinearMap.smul_apply, LinearMap.id_apply,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']) q)

/-- The embedding `Alg_K ↪ Cat_K` on 2-cells: a bimodule map `η : M ⟶ M'` goes to the natural
transformation `η ⊗_B − : M ⊗_B − ⟶ M' ⊗_B −`.
See more: Freed, The cobordism hypothesis, §5, unnumbered, prose (Example 5.7).
Catalogue: qt-con-embedding-of-algc-into-catc. -/
def leftModuleCatMap₂ {f f' : of A ⟶ of B} (η : f ⟶ f') : leftModuleCatMap f ⟶ leftModuleCatMap f'
    where
  app N := ModuleCat.ofHom (mkALinear (relTensorMap₂ η N) fun a x n => by
    have h : η.hom.hom (actLeftBil f a x) = actLeftBil f' a (η.hom.hom x) :=
      congrArg (fun φ => φ.hom (a ⊗ₜ[K] x)) η.hom.left_act_hom
    change RelTensor.mk f' N (η.hom.hom (actLeftBil f a x) ⊗ₜ[K] n) =
      RelTensor.mk f' N (actLeftBil f' a (η.hom.hom x) ⊗ₜ[K] n)
    rw [h])
  naturality N N' g := ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.congr_fun
    (RelTensor.hom_ext (φ := relTensorMap₂ η N' ∘ₗ relTensorMap f g)
      (ψ := relTensorMap f' g ∘ₗ relTensorMap₂ η N) fun _ _ => rfl) q)

end MoritaAlg

end

end EmbeddingFunctor

section FunctorDualActions

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

namespace LeftModuleFunctor

/-- An isomorphism of `Fun_C(M, N)` from a left `C`-module natural isomorphism of the underlying
functors (the inverse is then a left `C`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isoMk [MonoidalLeftAction C M] [MonoidalLeftAction C N] {F G : LeftModuleFunctor k C M N}
    (e : F.obj.toFunctor ≅ G.obj.toFunctor) (he : NatTrans.IsLeftLinear C e.hom) : F ≅ G :=
  CatLib.ModuleFunctor.subcategoryIso e (fun c n => (he c n).symm)

variable (D : Type u₄) [Category.{v₄} D] [MonoidalCategory D]

section RightAction

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [t : CatLib.BimoduleCategory C D M]
  [MonoidalLeftAction C N]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]

/-- The object `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)` of `Fun_C(N, M)`, for a `C`-`D`-bimodule category `M` with
`− ⊙ᵣ d` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `M`. For `M = C` (`d = c`, `− ⊗ c`) this is the right `C`-action on `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem post_stable (F : LeftModuleFunctor k C N M) (d : D) :
    objects k C N M (F.obj.comp (t.rightTranslations.obj d)) := by
  exact CatLib.IsRightExactLinear.comp (F := F.obj.toFunctor)
    (G := MonoidalRightAction.actionRight M d) F.property ⟨inferInstance, inferInstance, inferInstance⟩

/-- The right `D`-action on `Fun_C(N, M)` by post-composition, `F ⊙ᵣ d = F ⋙ (− ⊙ᵣ d)`, for a
`C`-`D`-bimodule category `M` on which each `− ⊙ᵣ d` is additive, `k`-linear and right exact. For
`M = C` it is the right `C`-action `F ↦ F(−) ⊗ c` on the functor dual `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
noncomputable instance rightAction : MonoidalRightAction D (LeftModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.postAction (objects k C N M) (D := D) (post_stable D)

end RightAction

section LeftAction

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalRightAction E N]
  [s : CatLib.BimoduleCategory C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight N e)]

/-- The object `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F` of `Fun_C(N, M)`, for a `C`-`E`-bimodule category `N` with
`− ⊙ᵣ e` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `N`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem pre_stable (e : E) (F : LeftModuleFunctor k C N M) :
    objects k C N M ((s.rightTranslations.obj e).comp F.obj) := by
  exact CatLib.IsRightExactLinear.comp (F := MonoidalRightAction.actionRight N e)
    (G := F.obj.toFunctor) ⟨inferInstance, inferInstance, inferInstance⟩ F.property

/-- The left `E`-action on `Fun_C(N, M)` by pre-composition, `e ⊙ₗ F = (− ⊙ᵣ e) ⋙ F`, for a
`C`-`E`-bimodule category `N` on which each `− ⊙ᵣ e` is additive, `k`-linear and right exact. For
`_C N_D` and `M = C` it is the left `D`-action `F ↦ F(− ⊙ᵣ d)` on the functor dual `Fun_C(N, C)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
noncomputable instance leftAction : MonoidalLeftAction E (LeftModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.preAction (objects k C N M) (E := E) (pre_stable E)

end LeftAction

section Bimodule

variable (E : Type u₅) [Category.{v₅} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [t : CatLib.BimoduleCategory C D M]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [s : CatLib.BimoduleCategory C E N]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalRightAction.actionRight N e)]

/-- The bimodule structure of `Fun_C(N, M)`, for bimodule categories `_C M_D` and `_C N_E` on
which each `− ⊙ᵣ d` and `− ⊙ᵣ e` is additive, `k`-linear and right exact: the left `E`-action
`leftAction` and the right `D`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ d = (− ⊙ᵣ e) ⋙ F ⋙ (− ⊙ᵣ d) = e ⊙ₗ (F ⊙ᵣ d)`. For `_C N_D`
and `M = C` it makes the functor dual `Fun_C(N, C)` a `D`-`C`-bimodule category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
noncomputable instance bimoduleAction : CatLib.BimoduleCategory E D (LeftModuleFunctor k C N M) :=
  CatLib.ModuleFunctor.prePostAction (objects k C N M) (D := D) (E := E)
    (pre_stable E) (post_stable D)

end Bimodule

end LeftModuleFunctor

end FunctorDualActions

noncomputable section FunctorDualRight

variable {k : Type w} [Field k] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]

namespace RightModuleFunctor

open MonoidalOpposite
attribute [local instance] monoidalOppositeLeftAction monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An isomorphism of `Fun_D(M, N)` from a right `D`-module natural isomorphism of the underlying
functors (the inverse is then a right `D`-module transformation).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def isoMk [MonoidalRightAction D M] [MonoidalRightAction D N] {F G : RightModuleFunctor k D M N}
    (e : F.functor ≅ G.functor) (he : NatTrans.IsRightLinear D e.hom) : F ≅ G :=
  CatLib.ModuleFunctor.subcategoryIso e (fun X m => (he m X.unmop).symm)

section LeftAction

variable (E : Type u₄) [Category.{v₄} E] [MonoidalCategory E]
  [MonoidalRightAction D M] [MonoidalRightAction D N] [MonoidalLeftAction E N]
  [b : CatLib.BimoduleCategory E D N]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Additive]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N e)]

/-- The object `e ⊙ₗ F = F ⋙ (e ⊙ₗ −)` of `Fun_D(M, N)`, for an `E`-`D`-bimodule category `N`
with `e ⊙ₗ −` additive, `k`-linear and right exact; its lineator is built from the middle
associator of `N`. For `N = D` (`e = d`, `d ⊗ −`) this is the left `D`-action on `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem post_stable (F : RightModuleFunctor k D M N) (e : Eᴹᵒᵖ) :
    LeftModuleFunctor.objects k Dᴹᵒᵖ M N (F.obj.comp (b.leftTranslations.obj e)) :=
  CatLib.IsRightExactLinear.comp (F := F.functor)
    (G := MonoidalLeftAction.actionLeft N e.unmop) F.property ⟨inferInstance, inferInstance, inferInstance⟩

/-- The left `E`-action on `Fun_D(M, N)` by post-composition, `e ⊙ₗ F = F ⋙ (e ⊙ₗ −)`, for an
`E`-`D`-bimodule category `N` on which each `e ⊙ₗ −` is additive, `k`-linear and right exact. For
`N = D` it is the left `D`-action `F ↦ d ⊗ F(−)` on the functor dual `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance leftAction : MonoidalLeftAction E (RightModuleFunctor k D M N) :=
  letI := CatLib.ModuleFunctor.postAction (LeftModuleFunctor.objects k Dᴹᵒᵖ M N)
    (t := b.reverse) (post_stable E)
  leftActionOfMonoidalOppositeRightAction E _

end LeftAction

section RightAction

variable (C : Type u₅) [Category.{v₅} C] [MonoidalCategory C]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [a : CatLib.BimoduleCategory C D M]
  [MonoidalRightAction D N]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
  [∀ c : C, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]

/-- The object `F ⊙ᵣ c = (c ⊙ₗ −) ⋙ F` of `Fun_D(M, N)`, for a `C`-`D`-bimodule category `M` with
`c ⊙ₗ −` additive, `k`-linear and right exact; its lineator is built from the middle associator
of `M`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
theorem pre_stable (c : Cᴹᵒᵖ) (F : RightModuleFunctor k D M N) :
    LeftModuleFunctor.objects k Dᴹᵒᵖ M N ((a.leftTranslations.obj c).comp F.obj) :=
  CatLib.IsRightExactLinear.comp (F := MonoidalLeftAction.actionLeft M c.unmop)
    (G := F.functor) ⟨inferInstance, inferInstance, inferInstance⟩ F.property

/-- The right `C`-action on `Fun_D(M, N)` by pre-composition, `F ⊙ᵣ c = (c ⊙ₗ −) ⋙ F`, for a
`C`-`D`-bimodule category `M` on which each `c ⊙ₗ −` is additive, `k`-linear and right exact. For
`N = D` it is the right `C`-action `F ↦ F(c ⊙ₗ −)` on the functor dual `Fun_D(M, D)`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
instance rightAction : MonoidalRightAction C (RightModuleFunctor k D M N) :=
  letI := CatLib.ModuleFunctor.preAction (LeftModuleFunctor.objects k Dᴹᵒᵖ M N)
    (s := a.reverse) (pre_stable C)
  rightActionOfMonoidalOppositeLeftAction C _

end RightAction

section Bimodule

variable (C : Type u₅) [Category.{v₅} C] [MonoidalCategory C]
  (E : Type u₄) [Category.{v₄} E] [MonoidalCategory E]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [a : CatLib.BimoduleCategory C D M]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
  [∀ c : C, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]
  [MonoidalLeftAction E N] [MonoidalRightAction D N] [b : CatLib.BimoduleCategory E D N]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Additive]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Linear k]
  [∀ e : E, Limits.PreservesFiniteColimits (MonoidalLeftAction.actionLeft N e)]

/-- The bimodule structure of `Fun_D(M, N)`, for bimodule categories `_C M_D` and `_E N_D` on
which each `c ⊙ₗ −` and `e ⊙ₗ −` is additive, `k`-linear and right exact: the left `E`-action
`leftAction` and the right `C`-action `rightAction`, with middle associator the identity of the
common underlying functor `(e ⊙ₗ F) ⊙ᵣ c = (c ⊙ₗ −) ⋙ F ⋙ (e ⊙ₗ −) = e ⊙ₗ (F ⊙ᵣ c)`. For
`N = D` it makes the functor dual `Fun_D(M, D)` a `D`-`C`-bimodule category.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
noncomputable instance bimoduleAction : CatLib.BimoduleCategory E C (RightModuleFunctor k D M N) :=
  CatLib.BimoduleCategory.unreverse (C := E) (D := C) (M := RightModuleFunctor k D M N)
    (CatLib.ModuleFunctor.prePostAction (LeftModuleFunctor.objects k Dᴹᵒᵖ M N)
      (s := a.reverse) (t := b.reverse) (pre_stable C) (post_stable E))

end Bimodule

end RightModuleFunctor

end FunctorDualRight

/-- `m : ι → M` is an *irredundant complete family of simple objects*: each `m i` is simple,
distinct indices give non-isomorphic objects, and every simple object is isomorphic to some `m i`
(that is, the `m i` represent each isomorphism class of simple objects exactly once).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 3.4.2.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
structure IsSimpleRepresentativeFamily {M : Type u₁} [Category.{v₁} M] [Preadditive M] {ι : Type*}
    (m : ι → M) : Prop where
  simple (i : ι) : Simple (m i)
  injective (i i' : ι) : Nonempty (m i ≅ m i') → i = i'
  complete (X : M) : Simple X → ∃ i, Nonempty (X ≅ m i)

/-- A *transpose-dual* of `F : M ⥤ N` relative to representatives `m i`, `n j` of the simple
objects of `M` and `N` (`IsSimpleRepresentativeFamily`): an additive `K`-linear functor `G : N ⥤ M`
with
`Hom(m i, G (n j)) ≅ F_ij*`, `F_ij = Hom(n j, F (m i))` the multiplicity space, balanced for the
actions of `End(m i)` and `End(n j)` (`multiplicityEquiv_comp`): so
`Hom(m i, G (n j)) ≅ F_ij*` as `End`-bimodules.
Regime: the source has finite semisimple bimodule categories; here `M`, `N` are any `K`-linear
categories, so this definition differs from the source, which works only in that regime.
Catalogue: qt-con-the-transpose-dual-functor-computing-adjoints-of-semisimple. -/
structure TransposeDual (K : Type w) [Field K] {M : Type u₁} [Category.{v₁} M] [Preadditive M]
    [Linear K M] {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear K N] {ι κ : Type*}
    (m : ι → M) (n : κ → N) (F : M ⥤ N) where
  /-- The transpose-dual functor `G : N ⥤ M`. -/
  functor : N ⥤ M
  [additive : functor.Additive]
  [linear : functor.Linear K]
  /-- `m` represents the simple objects of `M`. -/
  isSimpleRepresentatives_left : IsSimpleRepresentativeFamily m
  /-- `n` represents the simple objects of `N`. -/
  isSimpleRepresentatives_right : IsSimpleRepresentativeFamily n
  /-- The multiplicity spaces of `G` are the duals of the transposed ones of `F`. -/
  multiplicityEquiv (i : ι) (j : κ) :
    (m i ⟶ functor.obj (n j)) ≃ₗ[K] Module.Dual K (n j ⟶ F.obj (m i))
  /-- Not printed: the multiplicity pairing is balanced for the actions of `End(m i)` and
  `End(n j)`. -/
  multiplicityEquiv_comp (i : ι) (j : κ) (ψ : m i ⟶ m i) (φ : n j ⟶ n j)
      (x : m i ⟶ functor.obj (n j)) (y : n j ⟶ F.obj (m i)) :
    multiplicityEquiv i j (ψ ≫ x ≫ functor.map φ) y = multiplicityEquiv i j x (φ ≫ y ≫ F.map ψ)

attribute [instance] TransposeDual.additive TransposeDual.linear

section Serre

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A *trivialization of the Serre automorphism* `C_{**}` of `C` in `TC`, equivalently an
`ΩS²`-homotopy fixed point structure on `C`: an invertible bimodule functor `C_{**} → C`, i.e. an
object `X` of the Drinfeld cocenter (`X ⊗ U ≅ U** ⊗ X`) with an inverse `X⁻¹`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.1, p. 75, prose.
Catalogue: qt-con-s-homotopy-fixed-point-structure-on-tc-from-a-trivialization. -/
structure SerreTrivialization where
  /-- The bimodule functor `C_{**} → C`, as its value `X` with twisted half-braiding. -/
  obj : DrinfeldCocenter C
  /-- The inverse object `X⁻¹`. -/
  inv : C
  /-- `X ⊗ X⁻¹ ≅ 𝟙`. -/
  unitIso : obj.1 ⊗ inv ≅ 𝟙_ C
  /-- `X⁻¹ ⊗ X ≅ 𝟙`. -/
  counitIso : inv ⊗ obj.1 ≅ 𝟙_ C

variable {C}

/-- An *`ΩΣRP²`-homotopy fixed point structure* extending the `ΩS²` one `T`, for the Radford
equivalence `R` (an object of the `(**)²`-twisted centre): an isomorphism `T ⊠_C T ≅ R`, i.e.
`X ⊗ X ≅ R` carrying the composite twisted half-braiding of `X ⊗ X` to that of `R`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.5.2, p. 76, prose.
Catalogue: qt-con-rp-homotopy-fixed-point-structure-on-tc-from-the-radford-equ. -/
structure SerreTrivialization.RadfordLift (T : SerreTrivialization C)
    (R : TwistedCenter ((rightDoubleDual C).monoidalPow 2)) where
  /-- The isomorphism `T ⊠_C T ≅ R_C` on underlying objects. -/
  iso : T.obj.1 ⊗ T.obj.1 ≅ R.1
  /-- `iso` intertwines `(X ⊗ X) ⊗ U ≅ U**** ⊗ (X ⊗ X)` with the half-braiding of `R`. -/
  comm (U : C) : iso.hom ▷ U ≫ (R.2.β U).hom =
    (α_ _ _ _).hom ≫ T.obj.1 ◁ (T.obj.2.β U).hom ≫ (α_ _ _ _).inv ≫
      (T.obj.2.β ((rightDoubleDual C).obj U)).hom ▷ T.obj.1 ≫ (α_ _ _ _).hom ≫
        (rightDoubleDual C).obj ((rightDoubleDual C).obj U) ◁ iso.hom

end Serre

end CategoryTheory
