# Common Centers and Extremal Spans of Irreducible Tensor Families

YURI ODAGIRI · Preprint · 30 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. None requires an unproved external theorem. The [transitive axiom dependencies](checks/Verify.lean) are limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Suppose every pairwise difference $x-y$ in a tensor family $S$ has matrix rank at most two across every flattening. Call this condition (B). It holds whenever a single tensor $D$ makes every $x-D$ simple, with zero allowed. Can the differences tell us whether such a **common center** exists?

For an irreducible family with at least five active factors, the answer comes from looking for **rank three**. Take $W=\mathrm{span}(S-S)$. A cut is detecting if some $w\in W$ has flattening rank at least three on that cut. A factor is active when the columns of its singleton flattenings of $W$ span a space of dimension at least two. Irreducibility is in the Zariski topology on field-valued points.

For an irreducible family satisfying (B) with at least five active factors, a center exists exactly when there is a detecting cut. Fix any cut $A$ with at least two active factors on each side and any scalar $\lambda\ne0,1$. An equivalent test is to find three points of $S$ with

$$
\mathrm{rank}\bigl(F_A((x_1-x_2)-\lambda(x_3-x_2))\bigr)\ge3,
$$

where $F_A$ is the flattening. A single failed triple is inconclusive. Already with three active factors, any center of an irreducible family is unique and a general triple recovers it by linear equations on any one active singleton cut.

**What can happen with fewer factors?** For an irreducible family satisfying (B) with a detecting cut and no center, the only possible lists of active support dimensions are $(3,3)$, $(2,2,m)$ with $m\ge3$, and $(2,2,2,2)$. Over every infinite field the respective maximum affine span dimensions are $9,4m,9$.

Over an infinite field, in four binary factors the quadratic model has dimension **three** and spans an affine space of dimension **nine**. Among irreducible families satisfying (B) without a center, this span is maximal. The largest dimension of the Zariski closure is **eight**, attained by a full block on three binary factors.

For $d\ge3$ factors of dimensions $n_i\ge2$, put $N=\max_i n_i$ and $T=1+\sum_i(n_i-1)$. Over every infinite field the maxima are as follows.

| Quantity maximized | Assumptions | Maximum |
| --- | --- | --- |
| Affine span dimension | Irreducible, (B), no center | $\max(T,4N,9\mathbf{1}_{d\ge4})$ |
| Krull dimension of the coordinate ring | Irreducible, (B), with or without the restriction of having no center | $\max(T,2N,8)$ |
| Dimension of a linear subspace | Every member has rank at most two on every cut | $\max(T,2N,8)$ |

The affine and linear upper bounds hold over any field. The linear maximum is attained even over a finite field. We classify equality for the affine span, including ties. For the coordinate ring, equality without a center forces the Zariski closure to be an affine subspace. With a center, equality requires the maximum to equal $T$ and the closure to be the entire translated cone of simple tensors.

Over any field, every subfamily of the four-factor model satisfies (B), including after embedding its factors, adjoining fixed factors and translating. Over an infinite field, any such subfamily with affine span dimension nine has no center. Neither conclusion requires irreducibility.

In the four-active-factor case with a detecting cut and no center, an irreducible family satisfying (B) with affine span dimension at least eight lies in the quadratic model after the allowed changes of coordinates. Over an infinite field the seven-dimensional example avoids the model under every permutation, change of bases and translation.

## Palomar comparison

The [Challenge](PalomarC3a/Challenge.lean) starts from coordinate arrays over a field and imports only mathlib modules. The [Solution](PalomarC3a/Solution.lean) proves the five statements in [comparator.json](comparator.json) using the library in this repository. The [formalization record](formalization.yaml) lists the sources, scope and roles of AI systems.

| Declaration in `PalomarC3a` | Result in the paper | Proof in the library |
| --- | --- | --- |
| `center_criterion` | With at least five active axes, a center exists exactly when a direction has rank at least three on some cut. It is then unique (Theorems 1.1 and 5.2). | [`common_center`](IrreducibleTensorCenters/Exception.lean), [`center_iff_highRank`](IrreducibleTensorCenters/CenterFrame.lean) |
| `three_point_test` | Under the same assumptions, test any eligible cut and any scalar outside $\lbrace 0,1\rbrace$ using three points (Theorem 5.2). | [`center_iff_three_point`](IrreducibleTensorCenters/CenterFrame.lean) |
| `affine_upper` | The affine dimension bound without a center holds over any field (after Theorem 1.2). | [`affine_upper`](IrreducibleTensorCenters/Upper.lean) |
| `affine_maximum` | The sharp affine dimension bound without a center over every infinite field (Theorem 1.2). | [`affine_maximum`](IrreducibleTensorCenters/Maximum.lean) |
| `closure_maxima` | The two sharp bounds on the Krull dimension of the coordinate ring over every infinite field (Theorem 1.3). | [`dimension_maxima`](IrreducibleTensorCenters/Dimension.lean) |

All five results concern irreducible families satisfying (B). For the dimension bounds each factor has dimension at least two, and attainment assumes at least three factors. In the Challenge, a cut is eligible when each side contains at least two active axes or has support dimension at least three. The repeated rows and columns in `flatten` let every cut use the same index type. The Solution proves that irreducibility tested by multivariate polynomials agrees with the library's test by polynomial functions.

The comparison omits the exceptional formats in Theorem 1.1, the recovery and genericity conclusions in Theorem 5.2, and the classifications of equality cases. The full library and paper are unchanged from the [paper release](https://github.com/ixixi/irreducible-tensor-centers/tree/51197b7234b6f6761f5b5b6e7de9b3162b9dbf5f). Only the five statements in the Challenge contain deliberate proof placeholders.

To build both comparison modules and compare the statements, run

```sh
lake build PalomarC3a.Challenge PalomarC3a.Solution
lake comparator --config=comparator.json
```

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
export SOURCE_DATE_EPOCH=1798560000 FORCE_SOURCE_DATE=1
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Licenses

The original code in this project is available under the [Apache License 2.0](LICENSE). Lean, mathlib and their dependencies retain their own licenses. The [paper](https://doi.org/10.5281/zenodo.25764463) and its LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
