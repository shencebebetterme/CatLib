/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:13:22 +08:00
-/
module

public import CatLib.RepresentationTheory.PermutedSummands
public import CatLib.RepresentationTheory.Projective.Basic
public import CatLib.RepresentationTheory.Projective.TensorProduct

/-! # Orbitwise reciprocity for projective intertwiners

For two representations with the same factor set, the conjugation action
on the space of linear maps is an ordinary representation. A decomposition
of the target permuted by the projective operators then gives a product of
local intertwining spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep
open CategoryTheory PermutedSummands MulAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {G : Type*} [Group G] {α : G → G → kˣ}
  (X Y : ProjectiveRep α)

/-- Act on linear maps by `f ↦ Y.ρ g ∘ f ∘ (X.ρ g)⁻¹`. -/
def conjugateMap (g : G) : Module.End k (X.V →ₗ[k] Y.V) :=
  ((X.ρEquiv g).arrowCongr (Y.ρEquiv g)).toLinearMap

theorem conjugateMap_apply (g : G) (f : X.V →ₗ[k] Y.V) (x : X.V) :
    conjugateMap X Y g f (X.ρ g x) = Y.ρ g (f x) := by
  change Y.ρ g (f ((X.ρEquiv g).symm (X.ρEquiv g x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The common multiplier cancels on the space of linear maps. -/
def conjugation : Representation k G (X.V →ₗ[k] Y.V) where
  toFun := conjugateMap X Y
  map_one' := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    exact (by simpa using conjugateMap_apply X Y 1 f x : conjugateMap X Y 1 f x = f x)
  map_mul' g h := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (X.ρ_bijective g).2 x
    obtain ⟨t, rfl⟩ := (X.ρ_bijective h).2 z
    change conjugateMap X Y (g*h) f (X.ρ g (X.ρ h t)) =
      conjugateMap X Y g (conjugateMap X Y h f) (X.ρ g (X.ρ h t))
    rw [conjugateMap_apply, conjugateMap_apply, X.ρ_mul_apply, map_smul,
      conjugateMap_apply, Y.ρ_mul_apply]

/-- A map is fixed under conjugation by `g` exactly when it intertwines
the two operators for `g`. -/
theorem conjugation_eq_iff (g : G) (f : X.V →ₗ[k] Y.V) :
    conjugation X Y g f = f ↔ ∀ x, f (X.ρ g x) = Y.ρ g (f x) := by
  change conjugateMap X Y g f = f ↔ _
  constructor
  · intro h x
    exact (LinearMap.congr_fun h (X.ρ g x)).symm.trans (conjugateMap_apply X Y g f x)
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (X.ρ_bijective g).2 x
    rw [conjugateMap_apply, h]

/-- The equivariant arrows are precisely the fixed vectors. -/
def homInvariantsEquiv : (X ⟶ Y) ≃ₗ[k] (conjugation X Y).invariants :=
  (homLinearEquiv X Y).trans (LinearEquiv.ofEq _ _ (by
    ext f
    exact forall_congr' fun g => (conjugation_eq_iff X Y g f).symm))

variable {I : Type*} [MulAction G I] {A : I → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
  (e : (∀ i, A i) ≃ₗ[k] Y.V)

/-- A projective representation with summands permuted by the group. -/
def PermutesSummands : Prop :=
  ∀ (g : G) (i : I) (x : A i), ∃ y, Y.ρ g (inclusion e i x) = inclusion e (g • i) y

theorem permutes_conjugation (h : PermutesSummands Y e) :
    Permutes (conjugation X Y) (onHom X.V e) := by
  intro g i f
  let p := conjugateMap X Y g (inclusion (onHom X.V e) i f)
  refine ⟨(LinearMap.proj (g • i)).comp (e.symm.toLinearMap.comp p), ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (X.ρ_bijective g).2 v
  rw [onHom_inclusion_apply]
  change p (X.ρ g x) = component e (g • i) (p (X.ρ g x))
  obtain ⟨_, hy⟩ := h g i (f x)
  unfold p
  rw [conjugateMap_apply, onHom_inclusion_apply, hy, component_same]

/-- The maps to one summand intertwining the restriction to its stabilizer. -/
def localHom (i : I) : Submodule k (X.V →ₗ[k] A i) :=
  fixed (conjugation X Y) (onHom X.V e) i

theorem mem_localHom (i : I) (f : X.V →ₗ[k] A i) :
    f ∈ localHom X Y e i ↔
      ∀ g : G, g • i = i → ∀ x, inclusion e i (f (X.ρ g x)) = Y.ρ g (inclusion e i (f x)) := by
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  simpa only [onHom_inclusion_apply] using
    conjugation_eq_iff X Y g (inclusion (onHom X.V e) i f)

variable [Fintype I]

/-- Restriction to orbit representatives is a linear equivalence, with no
assumption on the characteristic or the order of the group. -/
def orbitHomEquiv (h : PermutesSummands Y e) : (X ⟶ Y) ≃ₗ[k]
    (∀ o : orbitRel.Quotient G I, localHom X Y e o.out) :=
  (homInvariantsEquiv X Y).trans (invariantsEquiv (permutes_conjugation X Y e h))

@[simp] theorem orbitHomEquiv_apply (h : PermutesSummands Y e) (f : X ⟶ Y)
    (o : orbitRel.Quotient G I) (x : X.V) :
    (orbitHomEquiv X Y e h f o).val x = e.symm (f.hom.hom x) o.out := rfl

section Stabilizer
variable {H : Type*} [Group H] (i : I) (φ : H →* G)
    (hit : ∀ g : G, g • i = i ↔ ∃ t : H, φ t = g)
    (Z : ProjectiveRep (fun g h => α (φ g) (φ h))) (d : A i ≃ₗ[k] Z.V)
    (act : ∀ (g : H) (x : A i), Y.ρ (φ g) (inclusion e i x) =
      inclusion e i (d.symm (Z.ρ g (d x))))

/-- Identify a local intertwining space with the categorical Hom for a
specified model `Z` of the projective stabilizer representation. -/
def localHomEquiv : localHom X Y e i ≃ₗ[k] (X.pullback φ ⟶ Z) where
  toFun f := ⟨ModuleCat.ofHom (d.toLinearMap.comp f.val), by
    intro g x
    have a := (mem_localHom X Y e i f.val).mp f.property (φ g)
      ((hit _).mpr ⟨g, rfl⟩) x
    rw [act] at a
    exact (d.eq_symm_apply.mp (inclusion_injective e i a))⟩
  invFun f := ⟨d.symm.toLinearMap.comp f.hom.hom, by
    rw [mem_localHom]
    intro g hg x
    obtain ⟨t, rfl⟩ := (hit g).mp hg
    rw [act]
    change inclusion e i (d.symm (f.hom.hom ((X.pullback φ).ρ t x))) =
      inclusion e i (d.symm (Z.ρ t (d (d.symm (f.hom.hom x)))))
    rw [d.apply_symm_apply, f.comm]⟩
  left_inv f := by
    apply Subtype.ext
    exact LinearMap.ext fun x => d.symm_apply_apply (f.val x)
  right_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => d.apply_symm_apply (f.hom.hom x)
  map_add' f g := by
    apply hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => d.map_add (f.val x) (g.val x)
  map_smul' r f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => d.map_smul r (f.val x)

end Stabilizer
end CatLib.ProjectiveRep
