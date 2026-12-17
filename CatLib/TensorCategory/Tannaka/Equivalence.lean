/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:19:47 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Comparison
public import CatLib.TensorCategory.Tannaka.Separator
public import CatLib.Models.FiniteGroupRepresentations
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import Mathlib.Algebra.Group.Shrink

/-! # Equivalence with the representations of the tensor automorphism group

The orbit basis identifies the comparison image of the representing object
with a free representation on one generator. Evaluation there shows that
the comparison is full, and Maschke's theorem gives essential surjectivity.
The proof works for finite semisimple right rigid categories whenever the
ordinary interchange of vector spaces lifts through the fiber functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe w u v s
variable {k : Type w} [Field k]

section Orbit
variable {G : Type s} [Group G] {M : FDRep k G}
    (b : Module.Basis G k M) (x : M) (hb : ∀ g, M.ρ g x = b g)

include b hb in
/-- A representation with basis `(g · x)_{g ∈ G}` is free on `x`.
Every vector `y` determines a unique intertwiner sending `x` to `y`. -/
theorem orbit_eval_bijective (V : FDRep k G) :
    Function.Bijective (fun f : M ⟶ V => f.hom.hom.hom x) := by
  constructor
  · intro f g eq
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply b.ext
    intro h
    have nat (l : M ⟶ V) : l.hom.hom.hom (M.ρ h x) = V.ρ h (l.hom.hom.hom x) :=
      DFunLike.congr_fun (congrArg (fun a => a.hom.hom) (l.comm h)) x
    change f.hom.hom.hom x = g.hom.hom.hom x at eq
    rw [← hb, nat, nat, eq]
  · intro y
    let f := b.constr k (fun g => V.ρ g y)
    have fb (g : G) : f (b g) = V.ρ g y := b.constr_basis k _ g
    refine ⟨⟨InducedCategory.homMk (ModuleCat.ofHom f), ?_⟩, ?_⟩
    · intro g
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply b.ext
      intro h
      change f (M.ρ g (b h)) = V.ρ g (f (b h))
      rw [fb, ← hb, ← Module.End.mul_apply, ← map_mul, hb, fb, map_mul]
      rfl
    · change f x = y
      simpa [← hb] using fb 1

include b hb in
/-- The orbit-basis criterion makes `M` a separator of representations. -/
theorem separator_of_orbit : IsSeparator M := by
  apply (Preadditive.isSeparator_iff _).mpr
  intro X Y f zero
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨u, rfl⟩ := (orbit_eval_bijective b x hb X).surjective y
  exact DFunLike.congr_fun (congrArg (fun a => a.hom.hom.hom) (zero u)) x

end Orbit

namespace Representative
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]
  (r : Representative F)

omit [MonoidalCategory C] [F.Monoidal] in
/-- Corepresenting a faithful vector-valued functor produces a separator. -/
theorem separator [F.Faithful] : IsSeparator r.P := by
  apply (isSeparator_def _).mpr
  intro X Y f g eq
  apply F.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (r.e X).surjective x
  rw [← r.natural, ← r.natural, eq a]

variable [RightRigidCategory C] [IsAlgClosed k] [CharZero k]
  {G : Type w} [Group G] (e : G ≃* TensorAut F) (h : IsFiberFunctor k F)

include r in
/-- The actual comparison functor to `FDRep k G` is an equivalence
for every identification `G ≃ Aut⊗(F)`. -/
theorem comparison_isEquivalence (hf : LiftsFlip F)
    (ss : ∀ X : C, IsFiniteSemisimple X) :
    (comparison e.toMonoidHom h.finite).IsEquivalence := by
  let := h.finite
  let := h.faithful
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let K := comparison e.toMonoidHom h.finite
  let b : Module.Basis G k (K.obj r.P) := (r.basis hf).reindex e.toEquiv.symm
  let x : K.obj r.P := r.point
  have hb (g : G) : (K.obj r.P).ρ g x = b g := by
    rw [show b g = r.orbit (e g) by
      exact ((r.basis hf).reindex_apply e.toEquiv.symm g).trans (r.basis_apply hf (e g))]
    rfl
  let : Finite (TensorAut F) := r.finite
  let : Finite G := Finite.of_injective e e.injective
  let (X : C) : Projective X := projective_of_semisimple ss X
  let (X : C) : FiniteDimensional k (r.P ⟶ X) := (r.e X).symm.finiteDimensional
  let : K.Full := by
    apply full_of_separator k K r.separator
    intro Y f
    refine ⟨(r.e Y).symm (f.hom.hom.hom x), ?_⟩
    apply (orbit_eval_bijective b x hb (K.obj Y)).injective
    change (F.map _).hom r.point = f.hom.hom.hom x
    rw [r.map_point, LinearEquiv.apply_symm_apply]
  let (Y : FDRep k G) : Projective Y :=
    projective_of_semisimple (FiniteGroupRepresentations.semisimple k G) Y
  let : K.EssSurj := essSurj_of_separator k K (separator_of_orbit b x hb)
    (Functor.FullyFaithful.ofFullyFaithful K)
  exact { faithful := inferInstanceAs K.Faithful, full := inferInstanceAs K.Full,
          essSurj := inferInstanceAs K.EssSurj }

end Representative
end CatLib.Tannaka
