/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:34:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.OrbitGenerator
public import CatLib.TensorCategory.Module.ActionEnd.FullCenter

/-! # Reconstruction of exact modules over finite multitensor categories

Central elements of the action end are module endomorphisms of the identity.
Their restrictions to simples separate action orbits. An isomorphism of full
centers therefore matches the annihilators of simples *and* their action
orbits, even for decomposable module categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open MonoidalOpposite DualModuleCategory TensorFunctor
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts actionLeft_preservesFiniteColimits additiveRight
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] {C M N : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [FiniteAbelianCategory k M]
    [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
    [FiniteAbelianCategory k N]

local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k ⋙ Center.forget (D)

section
variable (k C M)

/-- Central elements of the action end are the endomorphisms of the
identity module functor. -/
def centralElements : (𝟙_ (Center C) ⟶ adjoint k C M) ≃ End (𝟙_ (D)) :=
  ((liftAdj k C M).homEquiv _ _).symm.trans
    (((Functor.Monoidal.εIso (J)).symm.homCongr (Iso.refl _)).trans
      (End.linearEquiv (R := k)).symm.toEquiv)

theorem centralElements_app (f : 𝟙_ (Center C) ⟶ adjoint k C M) (X : M) :
    (centralElements k C M f).asHom.unmop.hom.hom.app X =
      (λₗ[C] X).inv ≫ (operations k C M).eval f.f X := by
  change (𝟙 _ ≫ (λₗ[C] X).inv) ≫
    (f.f ⊵ₗ X ≫ ((liftAdj k C M).counit.app (𝟙_ (D))).unmop.hom.hom.app X) ≫
      𝟙 _ = _
  rw [id_comp, comp_id]
  rfl

end

variable [IsAlgClosed k]

theorem reachable_iff_central (ex : IsExactModuleAction C M) (i j : SimpleClass M) :
    ActionReachable C i j ↔ ∀ f : 𝟙_ (Center C) ⟶ adjoint k C M,
      (operations k C M).eval f.f i.rep = 0 → (operations k C M).eval f.f j.rep = 0 := by
  let q := Quotient.mk (actionOrbitSetoid k ex)
  let E := (centralElements k C M).trans (unitEndEquiv k ex).toEquiv
  have app (f : 𝟙_ (Center C) ⟶ adjoint k C M) (l : SimpleClass M) :
      (operations k C M).eval f.f l.rep = 0 ↔ E f (q l) = 0 := by
    have a := unitEndEquiv_app k ex (centralElements k C M f) (q l)
      (X := l.rep) ((simpleSupportIn_rep_iff _ _).mpr rfl)
    rw [centralElements_app] at a
    rw [← cancel_epi (λₗ[C] l.rep).inv, comp_zero, a, smul_eq_zero,
      or_iff_left (id_nonzero l.rep)]
    rfl
  constructor
  · intro h f z
    apply (app f j).mpr
    rw [show q j = q i from (Quotient.sound h).symm]
    exact (app f i).mp z
  · intro h
    by_contra n
    have ne : q i ≠ q j := fun e => n (Quotient.exact e)
    obtain ⟨f,hf⟩ := E.surjective (Function.update (fun _ => 0) (q j) 1)
    have z := (app f j).mp (h f ((app f i).mpr (by rw [hf, Function.update_of_ne ne])))
    rw [hf, Function.update_self] at z
    exact one_ne_zero z


/-- Exact module categories, including arbitrary finite direct sums of
components, are determined by the full center in the Drinfeld center. -/
theorem algebra_iso_iff (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N) :
    Nonempty ((algebra k C M).toMon ≅ (algebra k C N).toMon) ↔
      Nonempty (ModuleEquivalence C M N) := by
  refine ⟨?_, fun ⟨T⟩ => algebra_iso_of_equivalence k C M N T⟩
  rintro ⟨u⟩
  let v : underlying k C M ≅ underlying k C N := (Center.forget C).mapMon.mapIso u
  let a := operations k C M
  let b := operations k C N
  let c := b.restrict v.hom
  have d := operations_interpolate (k := k) ex
  have e := b.interpolates_restrict (operations_interpolate ey) v
  obtain ⟨r,w⟩ := a.exists_matching c (operations_detect k C M)
    (b.detects_restrict (operations_detect k C N) v) d e
  apply a.reconstruct_of_orbits c ex ey d e r w
  have z (i : SimpleClass M) (f : 𝟙_ (Center C) ⟶ adjoint k C M) :
      a.eval f.f i.rep = 0 ↔ b.eval (f ≫ u.hom.hom).f (r i).rep = 0 := by
    have eq : c.eval f.f (r i).rep = b.eval (f ≫ u.hom.hom).f (r i).rep :=
      b.eval_restrict v.hom _ _
    rw [← eq]
    exact ⟨(w i).1 _ _, (w i).2 _ _⟩
  intro i j
  rw [reachable_iff_central ex, reachable_iff_central ey]
  constructor
  · intro h g
    let f := g ≫ u.inv.hom
    have eq : f ≫ u.hom.hom = g :=
      (assoc _ _ _).trans ((congrArg (g ≫ ·) (congrArg Mon.Hom.hom u.inv_hom_id)).trans
        (comp_id _))
    exact eq ▸ ((z j f).mp ∘ h f ∘ (z i f).mpr)
  · intro h f
    exact (z j f).mpr ∘ h _ ∘ (z i f).mp


/-- A tensor equivalence of module duals which intertwines the actions
of the center determines a module equivalence. Only the underlying central
action functors are required to agree. -/
theorem reconstruct_of_action (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (F : DualModuleCategory C M k ⥤ DualModuleCategory C N k) [F.Monoidal] [F.IsEquivalence]
    (w : MonoidallyIsomorphic (centerAction C N k ⋙ Center.forget _)
      ((centerAction C M k ⋙ Center.forget _) ⋙ F)) :
    Nonempty (ModuleEquivalence C M N) :=
  (algebra_iso_iff (k := k) ex ey).mp (induced_of_square (liftAdj k C N) (liftAdj k C M) F w)

end CatLib.ActionEnd
