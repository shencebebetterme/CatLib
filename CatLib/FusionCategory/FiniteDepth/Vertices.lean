/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:46:22 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Criterion

/-! # Finite depth as finiteness of the simple summand classes -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Category MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category.{0} C] [Preadditive C] {k I : Type} [Field k] [Linear k C]
    {X Y Z : C}

theorem schur_iso (s : Function.Bijective (algebraMap k (End Y)))
    (f : Y ⟶ Y) (h : f ≠ 0) : IsIso f := by
  refine (isUnit_iff_isIso (End.of f)).mp ?_
  obtain ⟨c,e⟩ := s.surjective (End.of f)
  have z : c ≠ 0 := by
    intro w
    rw [w,map_zero] at e
    exact h (congrArg End.asHom e.symm)
  rw [← e]
  exact (isUnit_iff_ne_zero.mpr z).map _

theorem Resolves.contains {J : I → C} (h : Resolves J Y)
    (s : Function.Bijective (algebraMap k (End Y)))
    (t : ∀ i, Function.Bijective (algebraMap k (End (J i)))) :
    ∃ i, Nonempty (Y ≅ J i) := by
  obtain ⟨ι,_,a,p,q,w⟩ := h
  have z : 𝟙 Y ≠ 0 := by
    intro e
    exact one_ne_zero (s.injective (by rw [map_one,map_zero]; exact End.ext e))
  rw [← w] at z
  obtain ⟨i,_,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have := schur_iso s _ u
  have := mono_of_mono (p i) (q i)
  have v : q i ≫ p i ≠ 0 := fun e => u (by
    have g : q i = 0 := (cancel_mono (p i)).mp (by rw [e,zero_comp])
    rw [g,comp_zero])
  have := schur_iso (t (a i)) _ v
  have := epi_of_epi (q i) (p i)
  have e : p i ≫ q i ≫ inv (p i ≫ q i) = 𝟙 Y := by rw [← assoc,IsIso.hom_inv_id]
  exact ⟨a i,⟨⟨p i,q i ≫ inv (p i ≫ q i),e,
    (cancel_epi (p i)).mp (by rw [← assoc,e,id_comp,comp_id])⟩⟩⟩

variable [MonoidalCategory C]

variable (k X) in
/-- Isomorphism classes of the Schur summands of powers of X. -/
def Vertices : Set (Skeleton C) :=
  {v | ∃ Y : C, summand X Y ∧ Function.Bijective (algebraMap k (End Y)) ∧ toSkeleton Y = v}

theorem System.vertices (D : System k I X) :
    Vertices k X = Set.range (fun i => toSkeleton (D.obj i)) := by
  ext v
  constructor
  · rintro ⟨Y,⟨n,⟨r⟩⟩,s,rfl⟩
    obtain ⟨m,a,p,q,h⟩ := D.powers n
    have t : Resolves D.obj (tensorPowerObject X n) := ⟨Fin m,inferInstance,a,p,q,h⟩
    obtain ⟨i,⟨e⟩⟩ := ((Covers.of_retract r).resolve t).contains s D.scalar
    exact ⟨i,toSkeleton_eq_toSkeleton_iff.mpr ⟨e.symm⟩⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,D.occurs i,D.scalar i,rfl⟩

/-- A decomposition labels precisely the simple isomorphism classes,
without duplicating isomorphic summands. -/
def System.vertexEquiv (D : System k I X) : I ≃ Vertices k X :=
  Equiv.ofBijective (fun i => ⟨toSkeleton (D.obj i),_,D.occurs i,D.scalar i,rfl⟩) (by
    constructor
    · intro i j h
      obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp
        (show toSkeleton (D.obj i) = toSkeleton (D.obj j) from congrArg Subtype.val h)
      by_contra ne
      have z := e.hom_inv_id
      rw [D.orthogonal ne e.hom,zero_comp] at z
      exact zero_ne_one ((D.scalar i).injective (by rw [map_zero,map_one]; exact End.ext z))
    · intro v
      obtain ⟨i,h⟩ := (show v.val ∈ Set.range (fun i => toSkeleton (D.obj i)) by
        rw [← D.vertices]; exact v.property)
      exact ⟨i,Subtype.ext h⟩)

theorem System.finite_vertices [Finite I] (D : System k I X) : (Vertices k X).Finite := by
  rw [D.vertices]
  exact Set.finite_range _

/-- One level contains representatives of every simple class. -/
theorem common_level (r : Retract (𝟙_ C) X) (h : (Vertices k X).Finite) :
    ∃ n, ∀ Y : C, summand X Y → Function.Bijective (algebraMap k (End Y)) →
      Nonempty (Retract Y (tensorPowerObject X n)) := by
  have := h.to_subtype
  choose Y a s e using fun v : Vertices k X => v.property
  choose d b using a
  obtain ⟨n,hn⟩ := Finite.exists_le d
  refine ⟨n,fun Z u t => ?_⟩
  let v : Vertices k X := ⟨toSkeleton Z,Z,u,t,rfl⟩
  obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp (show toSkeleton (Y v) = toSkeleton Z from e v)
  exact ⟨((Retract.ofIso f.symm).trans (b v).some).trans (powerRetract r (hn v)).some⟩

theorem vertices_iff [IsAlgClosed k] [IsIdempotentComplete C] [MonoidalPreadditive C]
    (r : Retract (𝟙_ C) X)
    (levels : ∀ n, FiniteDimensional k (End (tensorPowerObject X n)) ∧
      IsSemisimpleRing (End (tensorPowerObject X n))) :
    (Vertices k X).Finite ↔ ∃ n, Full (stepProjection r n) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := common_level r h
    obtain ⟨_,_⟩ := levels (n+1)
    obtain ⟨d⟩ := Level.exists_of_semisimple k (tensorPowerObject X (n+1))
    let t (i) := (hn (d.obj i) ⟨n+1,⟨d.retract i⟩⟩ (d.scalar i)).some
    obtain ⟨ι,_,a,p,q,e⟩ := d.resolves
    refine ⟨n,?_⟩
    apply (full_iff (stepRetract r n)).mpr
    refine ⟨ι,inferInstance,fun i => p i ≫ (t (a i)).i,fun i => (t (a i)).r ≫ q i,?_⟩
    simp only [assoc,Retract.retract_assoc,e]
  · rintro ⟨n,h⟩
    obtain ⟨_,_⟩ := levels n
    obtain ⟨d⟩ := Level.exists_of_semisimple k (tensorPowerObject X n)
    exact (d.system r h).finite_vertices

end CatLib.FiniteDepth
