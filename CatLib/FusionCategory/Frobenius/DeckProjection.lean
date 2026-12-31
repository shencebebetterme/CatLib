/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:11:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricRoots

/-! # Projecting configuration automorphisms to the geometric deck group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

namespace Frame

variable (M : Frame A K) (Y : RootFrame P)

abbrev group := Diagonal.group 𝕜 (M.x Y) (colorPerm w)

theorem lift_deck (a : A.degree.ker) :
    ∃ g : M.group Y, ∀ s, g.val (M.j s) = M.j (a.val • s) := by
  obtain ⟨g,h⟩ := M.lift a
  refine ⟨⟨g,⟨Y.perm a.val,Y.colors _⟩,fun i => ?_⟩,h⟩
  exact (h _).trans (congrArg M.j (Y.act a.val i).symm)

theorem full (large : n ≤ Nat.card l) : Full 𝕜 (M.x Y) (colorPerm w) := by
  intro s
  obtain ⟨a,e⟩ := Y.geometric_permutation A large s.val s.2
  obtain ⟨g,h⟩ := M.lift_deck Y a
  refine ⟨g,fun i => ?_⟩
  rw [← e]
  exact (h _).trans (congrArg M.j (Y.act a.val i).symm)

theorem base_fixed (g : M.group Y) (r : Base w l) :
    g.val (M.j (algebraMap (Base w l) P.S r)) = M.j (algebraMap (Base w l) P.S r) := by
  obtain ⟨s,hs⟩ := g.property
  have e : encode w (M.x Y) = encode w (g.val.toRingHom ∘ M.x Y) :=
    (orbit w (g.val.injective.comp (M.independent Y).injective)).mpr
      ⟨s.val,s.property,funext fun i => (hs i).symm⟩
  rw [encode_map,x,Y.encode_at] at e
  have t : (g.val.toRingHom.comp M.j).comp (algebraMap (Base w l) P.S) =
      M.j.comp (algebraMap (Base w l) P.S) := by
    apply ringHom_ext
    · intro b
      simp only [RingHom.comp_apply,← M.base,M.constant]
      exact g.val.commutes _
    exact fun i => (congrFun e i).symm
  exact DFunLike.congr_fun t r

theorem descends (g : M.group Y) :
    ∃ a : A.degree.ker, ∀ s, M.j (a.val • s) = g.val (M.j s) := by
  obtain ⟨a,h⟩ := P.transitive (g.val.toRingHom.comp M.j) M.j (M.base_fixed Y g)
  refine ⟨⟨a,(fixed_constants (C := A) _).mpr ?_⟩,h⟩
  intro c
  apply M.inj
  exact (h _).trans (by rw [RingHom.comp_apply,M.constant]; exact g.val.commutes _)

theorem unique {a b : A.degree.ker} (e : ∀ s, M.j (a.val • s) = M.j (b.val • s)) : a = b := by
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply M.faithful
  intro s
  rw [mul_smul,← M.inj (e s),inv_smul_smul]

def deck : M.group Y →* A.degree.ker where
  toFun g := (M.descends Y g).choose
  map_one' := M.unique fun s => by rw [(M.descends Y _).choose_spec,Subgroup.coe_one,Subgroup.coe_one,one_smul]; rfl
  map_mul' a b := M.unique fun s => by
    rw [(M.descends Y _).choose_spec,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,(M.descends Y a).choose_spec,
      (M.descends Y b).choose_spec]
    rfl

theorem acts (g : M.group Y) (s) : M.j ((M.deck Y g).val • s) = g.val (M.j s) :=
  (M.descends Y _).choose_spec _

theorem deck_onto : Surjective (M.deck Y) := by
  intro a
  obtain ⟨g,h⟩ := M.lift_deck Y a
  exact ⟨g,M.unique fun s => (M.acts Y g s).trans (h s)⟩

end Frame
end Detectors

end CatLib.Frobenius.External.Companion.Specialization
