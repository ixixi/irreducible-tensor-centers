# Common Centers and Extremal Spans of Irreducible Tensor Families

YURI ODAGIRI · Preprint · 29 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

When can one translate a tensor family into the cone of simple tensors?
Condition (B) requires every pairwise difference to have matrix rank
at most two across every cut.

Write `W` for the span of the differences. A cut is detecting if some
member of `W` has rank at least three on that cut. A factor is active
when the columns of the singleton flattenings of `W` span a space of
dimension at least two. Irreducibility refers to the Zariski topology
on field-valued points.

For an irreducible family satisfying (B) with at least five active
factors, a center exists exactly when some cut is detecting. In that
case a general triple recovers the unique center. A single failed
triple does not rule out a center.

Suppose an irreducible family satisfies (B), has a detecting cut and
has no center. The only possible lists of active support dimensions
are (3,3), (2,2,m) for m ≥ 3, and (2,2,2,2). Over every infinite field
these three cases have respective maximum affine span dimensions
9, 4m and 9.

For any irreducible family with at least three active factors there
is at most one center. When it exists, a general triple determines
it by linear equations on any one active singleton cut.

For d ≥ 3 factors of dimensions nᵢ ≥ 2, set N = maxᵢ nᵢ and
T = 1 + Σᵢ(nᵢ − 1). Over every infinite field the following bounds
are attained.

| Quantity maximized | Assumptions | Maximum |
| --- | --- | --- |
| Affine span dimension | Irreducible, (B), no center | max(T, 4N, 9 · 1{d ≥ 4}) |
| Krull dimension of the coordinate ring | Irreducible, (B), with or without the restriction of having no center | max(T, 2N, 8) |
| Dimension of a linear subspace | Every member has rank at most two on every cut | max(T, 2N, 8) |

The affine and linear upper bounds hold over any field. The linear
maximum is attained even over a finite field. We classify equality
for the affine span, including ties. For the coordinate ring, equality
without a center forces the Zariski closure to be an affine subspace.
With a center, equality requires the maximum to equal T and the closure
to be the entire translated cone of simple tensors.

Over any field, every subfamily of the four-factor model satisfies (B), including
after embedding its factors, adjoining fixed factors and translating.
Over an infinite field, any such subfamily with affine span dimension
nine has no center. Neither conclusion requires irreducibility.

In the four-active-factor case with a detecting cut and no center,
an irreducible family satisfying (B) with affine span dimension at
least eight lies in the quadratic model after the allowed changes
of coordinates. Over an infinite field the seven-dimensional example
avoids the model under every permutation, change of bases and
translation.

## Lean verification

The project uses Lean 4.35.0 and the mathlib revision recorded in
[lake-manifest.json](lake-manifest.json). From this directory, run

```sh
lake build
lake env lean checks/Verify.lean
lake env lean checks/Applications.lean
```

[IrreducibleTensorCenters.lean](IrreducibleTensorCenters.lean) imports
the proofs. The [audit](checks/Verify.lean) prints types, proof terms
and axiom dependencies. The [application checks](checks/Applications.lean)
specialize the main theorems to an algebraically closed field and
test the four-factor converse on arbitrary subfamilies. They also
check the two dimension maxima in four binary factors, the product
family with a two-dimensional largest factor and the ranks
of differences after adjoining fixed factors.
The namespace is `IrreducibleTensorCenters`.

| Result | File | Declarations |
| --- | --- | --- |
| Flattening ranks and support dimensions | [Coordinates](IrreducibleTensorCenters/Coordinates.lean) | `rank_compact`, `dim_compact` |
| Ranks of differences and their linear span | [Tensor](IrreducibleTensorCenters/Tensor.lean) | `ConditionB`, `HighRank`, `LowRank` |
| Intersection of column planes | [MatrixPlanes](IrreducibleTensorCenters/MatrixPlanes.lean) | `pair_intersect`, `planes_common_vector`, `col_common_vector` |
| Pure tensor characterization | [MatrixSimple](IrreducibleTensorCenters/MatrixSimple.lean) | `simple_iff` |
| Graph intersections | [Graph](IrreducibleTensorCenters/Graph.lean) | `graph_intersection_equiv`, `graph_intersection_dim`, `graph_intersection_codim_two` |
| Separation on disjoint blocks | [Centered](IrreducibleTensorCenters/Centered.lean) | `mCols_sub_eq_of_disjoint`, `split_residual_le_support` |
| Uniqueness | [Support](IrreducibleTensorCenters/Support.lean) | `center_unique` |
| Effective dimensions and existence | [Exception](IrreducibleTensorCenters/Exception.lean) | `exceptional`, `common_center` |
| Dimension bound in the four-leg case | [Upper](IrreducibleTensorCenters/Upper.lean) | `four_exception_bound` |
| The low-rank regime | [AffineLow](IrreducibleTensorCenters/AffineLow.lean) | `lowRank_bound` |
| Upper bound in all formats | [Upper](IrreducibleTensorCenters/Upper.lean) | `affine_upper` |
| Attainment and maximum | [Maximum](IrreducibleTensorCenters/Maximum.lean) | `affine_attained`, `affine_maximum` |
| Three-point detection | [CenterFrame](IrreducibleTensorCenters/CenterFrame.lean) | `center_iff_highRank`, `center_iff_three_point`, `triple_recover` |
| Linear recovery | [CenterPolar](IrreducibleTensorCenters/CenterPolar.lean) | `center_unique_active`, `recover_single_cut`, `center_linear_test` |
| Three-by-three example | [RealizeThree](IrreducibleTensorCenters/RealizeThree.lean) | `ThreeChart.graph_iff`, `ThreeChart.alt_principal`, `ThreeChart.point_rank`, `ThreeChart.realize_three_three` |
| Product example | [RealizeProduct](IrreducibleTensorCenters/RealizeProduct.lean) | `realize_product` |
| Four-factor example | [RealizeFourChart](IrreducibleTensorCenters/RealizeFourChart.lean) | `FourChart.realize_four` |
| Linear maximum | [LowExamples](IrreducibleTensorCenters/LowExamples.lean) | `lowRank_maximum`, `lowRank_boundary` |
| Containment in one tangent space | [TangentLarge](IrreducibleTensorCenters/TangentLarge.lean) | `large_lowRank_tangent` |
| Four-factor rigidity | [Rigid](IrreducibleTensorCenters/Rigid.lean) | `four_rigid` |
| Four-factor converse | [RigidConverse](IrreducibleTensorCenters/RigidConverse.lean) | `IsFour.condition`, `IsFour.no_center`, `four_converse` |
| Arbitrary subfamilies | [RigidSubfamily](IrreducibleTensorCenters/RigidSubfamily.lean) | `FourChart.transformed_condition`, `FourChart.transformed_converse` |
| Rank of individual points | [SevenChart](IrreducibleTensorCenters/SevenChart.lean) | `FourChart.Seven.family_rank` |
| Four-factor threshold | [Seven](IrreducibleTensorCenters/Seven.lean) | `FourChart.Seven.seven_counterexample` |
| Affine equality cases | [Extremal](IrreducibleTensorCenters/Extremal.lean) | `ExtremalTypes`, `extremal_affine_types` |
| Tied maxima | [ExtremalTies](IrreducibleTensorCenters/ExtremalTies.lean) | `affine_ties_iff`, `extremal_ties` |
| Coordinate ring | [DimensionBasic](IrreducibleTensorCenters/DimensionBasic.lean) | `pointIdeal`, `familyDim`, `Irred.dim_image_le` |
| Krull dimension maxima | [Dimension](IrreducibleTensorCenters/Dimension.lean) | `dimension_maxima`, `dim_noncentered_eq`, `dim_centered_eq` |
| Successful and failed samples | [CenterSamples](IrreducibleTensorCenters/CenterSamples.lean) | `Sample.failed_triple`, `Sample.sample_only` |
| Recovery in ambient coordinates | [RigidReconstruct](IrreducibleTensorCenters/RigidReconstruct.lean) | `four_reconstruct` |
| Concrete eight-dimensional subfamily | [RigidIdentities](IrreducibleTensorCenters/RigidIdentities.lean) | `FourChart.Eight.eight_model` |
| Seven-dimensional obstruction under all basis changes | [SevenInvariant](IrreducibleTensorCenters/SevenInvariant.lean) | `FourChart.Seven.seven_obstruction` |
| Equality in ambient coordinates | [CoordinateTypes](IrreducibleTensorCenters/CoordinateTypes.lean) | `CoordinateTypes`, `extremal_coordinate_types` |
| The block spanned in a product placement | [ProductBlock](IrreducibleTensorCenters/ProductBlock.lean) | `ProductFrame.spans_iff`, `ProductFrame.spanning_properties` |
| Corresponding cuts and centers | [FixedRanks](IrreducibleTensorCenters/FixedRanks.lean) | `FixedInsertion.transport` |
| Both dimensions for the same embedded family in each row of Table 1 | [PlacedDimensions](IrreducibleTensorCenters/PlacedDimensions.lean) | `PlacedDimensions`, `placed_tangent`, `LowBlock.placed_pair`, `LowBlock.placed_triple`, `ProductCone.placed_product`, `FourChart.placed_model`, `ThreeChart.placed_family` |
| Exact product dimensions and the binary comparison | [ModelComparisons](IrreducibleTensorCenters/ModelComparisons.lean) | `product_example_exact`, `FourChart.binary_comparison` |

## Typesetting

To use the same build timestamp as the bundled PDF, run the following
from the `paper` directory.

```sh
export SOURCE_DATE_EPOCH=1798552800 FORCE_SOURCE_DATE=1
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```
