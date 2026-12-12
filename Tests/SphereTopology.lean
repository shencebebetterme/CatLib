import CatLib.TQFT.SphereTopology

/-! Both spheres used in the vacuum calculations, and their actual path classes. -/

open Metric CatLib.TQFT

example : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  simplyConnectedSpace_sphere 0

example : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  simplyConnectedSpace_sphere 1

example (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  have := simplyConnectedSpace_sphere 1
  exact SimplyConnectedSpace.paths_homotopic p _

#print axioms CatLib.TQFT.homotopic_trans_of_open_cover
#print axioms CatLib.TQFT.simplyConnectedSpace_of_two_open
#print axioms CatLib.TQFT.simplyConnectedSpace_of_punctured
#print axioms CatLib.TQFT.simplyConnectedSpace_sphere
