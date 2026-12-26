/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Coordinates of a morphism between pure tensors of a Deligne tensor product in a basis of the
morphisms of the second factor.
-/
public import CatLib.CategoryTheory.Abelian.Deligne.HomTensor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

@[expose] public section
open CatLib
/-! # Morphisms between pure tensors of a Deligne tensor product -/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v

namespace CatLib.TensorCategory

namespace IsDeligneTensorProduct

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [AdmitsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [AdmitsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A property of the morphisms `T (m, n) ⟶ T (m', n')` that holds for zero and for the
morphisms `T (f, g)` and is stable under sums holds for all of them. -/
theorem hom_induction {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {m m' : M}
    {n n' : N} {motive : ((T.obj m).obj n ⟶ (T.obj m').obj n') → Prop}
    (u : (T.obj m).obj n ⟶ (T.obj m').obj n')
    (pure : ∀ (f : m ⟶ m') (g : n ⟶ n'), motive ((T.map f).app n ≫ (T.obj m').map g))
    (add : ∀ u u', motive u → motive u' → motive (u + u')) : motive u := by
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom m m' n n'
  obtain ⟨z, rfl⟩ := e.surjective u
  induction z using TensorProduct.inductionOn with
  | tmul f g => rw [he]; exact pure f g
  | add z z' hz hz' => rw [map_add]; exact add _ _ hz hz'

/-- For a basis `b` of `Hom (n, n')`, the morphisms `T (m, n) ⟶ T (m', n')` have coordinates
in `Hom (m, m')`: the `i`-th coordinate of `T (f, g)` is the `i`-th coordinate of `g` times
`f`. The coordinates determine the morphism and are natural in `m` and in `m'`. -/
theorem exists_coordinates {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {n n' : N}
    {r : ℕ} (b : Module.Basis (Fin r) k (n ⟶ n')) :
    ∃ S : ∀ m m' : M, ((T.obj m).obj n ⟶ (T.obj m').obj n') →ₗ[k] Fin r → (m ⟶ m'),
      (∀ {m m' : M} (f : m ⟶ m') (g : n ⟶ n') (i : Fin r),
        S m m' ((T.map f).app n ≫ (T.obj m').map g) i = b.repr g i • f) ∧
      (∀ {m m' m'' : M} (u : (T.obj m).obj n ⟶ (T.obj m').obj n') (f : m' ⟶ m'') (i : Fin r),
        S m m'' (u ≫ (T.map f).app n') i = S m m' u i ≫ f) ∧
      (∀ {m m' m'' : M} (f : m ⟶ m') (u : (T.obj m').obj n ⟶ (T.obj m'').obj n') (i : Fin r),
        S m m'' ((T.map f).app n ≫ u) i = f ≫ S m' m'' u i) ∧
      ∀ m m' : M, Function.Injective (S m m') := by
  classical
  choose e he using fun m m' => hT.exists_linearEquiv_hom m m' n n'
  let S : ∀ m m' : M, ((T.obj m).obj n ⟶ (T.obj m').obj n') ≃ₗ[k] (Fin r → (m ⟶ m')) :=
    fun m m' => (e m m').symm ≪≫ₗ TensorProduct.equivFinsuppOfBasisRight b ≪≫ₗ
      Finsupp.linearEquivFunOnFinite k (m ⟶ m') (Fin r)
  have hS : ∀ {m m' : M} (f : m ⟶ m') (g : n ⟶ n') (i : Fin r),
      S m m' ((T.map f).app n ≫ (T.obj m').map g) i = b.repr g i • f := by
    intro m m' f g i
    rw [← he m m' f g]
    simp [S]
  refine ⟨fun m m' => (S m m').toLinearMap, hS, ?_, ?_, fun m m' => (S m m').injective⟩
  · intro m m' m'' u f i
    change S m m'' (u ≫ (T.map f).app n') i = S m m' u i ≫ f
    induction u using hT.hom_induction with
    | pure a g =>
      have h : ((T.map a).app n ≫ (T.obj m').map g) ≫ (T.map f).app n' =
          (T.map (a ≫ f)).app n ≫ (T.obj m'').map g := by
        rw [Category.assoc, (T.map f).naturality g, T.map_comp, NatTrans.comp_app,
          Category.assoc]
      rw [h, hS, hS, Linear.smul_comp]
    | add u u' h h' =>
      simp only [Preadditive.add_comp, map_add, Pi.add_apply, h, h']
  · intro m m' m'' f u i
    change S m m'' ((T.map f).app n ≫ u) i = f ≫ S m' m'' u i
    induction u using hT.hom_induction with
    | pure a g =>
      have h : (T.map f).app n ≫ (T.map a).app n ≫ (T.obj m'').map g =
          (T.map (f ≫ a)).app n ≫ (T.obj m'').map g := by
        rw [T.map_comp, NatTrans.comp_app, Category.assoc]
      rw [h, hS, hS, Linear.comp_smul]
    | add u u' h h' =>
      simp only [Preadditive.comp_add, map_add, Pi.add_apply, h, h']

variable {M' : Type (v + 1)} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [AdmitsFiniteAbelian k M']
variable {N' : Type (v + 1)} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [AdmitsFiniteAbelian k N']
variable {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P'] [Linear k P']

end IsDeligneTensorProduct

end CatLib.TensorCategory
