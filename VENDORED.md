# Vendored code
`FockHypersurfaces/` is copied without changes from the formalization of J. Ortega-Cerdà, A. Schuster, D. Varolin, *Interpolation and sampling hypersurfaces for the Bargmann–Fock space in higher dimensions* (MR2217685), commit `1f17597be45140ba002a6b6b1c46ef739830ff51` (Apache 2.0, same author). Only the files needed for `FockHypersurfaces.Hormander` and `FockHypersurfaces.Interpolation` are here.

## `FeketeManifolds/Geometry/Volume/Balls.lean`
From MR2956935 (https://github.com/joaquimortega/MR2956935, private), commit `fdc4a0fb600a6c7f002090bdb58435ed1fd46577`, file `BeurlingLandau/Manifold/Volume.lean`. Changes: namespace `FM.VolumeBalls`, imports, one docstring, and `exists_volume_ball` states the constant; one unused name was removed later. In `Geometry/Volume.lean`, `isVolume_iff` and `det_gram_eq` follow `BeurlingLandau/Manifold/Bridge.lean` of the same commit.

## `FeketeManifolds/Fock/Planar.lean`
From MR2217685 (same repository as `FockHypersurfaces/`), commit `6847d29`, files `FockHypersurfaces/Lines.lean` and `FockHypersurfaces/Sequences/Slices.lean`: only the declarations needed for the plane, namespace `FH`; the facts on separated sequences are now taken from AnalysisToolkit.
