# Cluster turns

CatLib adapts two arguments from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) under its [Apache 2.0 license](LICENSE).

* [Part09.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/ProfiniteCompletion/Part09.lean) defines rotation about a center, proves injectivity and uses two half rotations to compute a turn. [ClusterRotation](../../CatLib/BraidGroup/Configuration/ClusterRotation.lean) and [BlockRotation](../../CatLib/BraidGroup/Configuration/BlockRotation.lean) adapt this construction to CatLib's paths and its Artin presentation.
* [ArtinPart02.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/ArtinCoxeter/ArtinPart02.lean) enumerates the chosen labels first. [ClusterBraids](../../CatLib/FusionCategory/Frobenius/ClusterBraids.lean) adapts that enumeration and proves conjugacy for the discrete Artin group.

The adapted proofs use CatLib's pinned dependencies. No gln build or additional Lake package is required.
