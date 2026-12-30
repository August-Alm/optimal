# Graph templates and linking

## What crosses the library boundary?

`Artifact.save` writes a versioned JSON array containing the format tag,
payload and a checksum. Rebuild older libraries: their Scott-encoded values
cannot be mixed with tagged products. In `optimal-library-v3` the payload serves several
consumers:

| Consumer | Information retained |
| --- | --- |
| Name resolution and the editor | Sealed interface and original public `.opti` text |
| Dependent checker | Family declarations, dependent signatures and verified total equations |
| Erased checker | Erased signatures and a symbolic scheme per recursive group |
| Linker | Compiled graph templates and symbolic references |
| Loader | Library name and dependency fingerprints |

For `Math.twice`, sealing hides `add` from client source. Removing `add`
from the artifact would nevertheless break the compiled call inside `twice`.
Visibility is a property of the interface, while reachability depends on
the graph. Similarly, a client can reduce `Nat.add` in an index using its
equations without running the compiled graph for `Nat.add`.

```mermaid
flowchart LR
    Implementation[math.opt] --> Package[Package.library]
    Signature[math.opti] --> Package
    Package --> Lib[math.olib]
    Client[client.opt] --> Check[Check client]
    Lib -->|Interface and equations| Check
    Lib -->|Fresh rank constraints| Check
    Check --> Main[Root template]
    Main --> Link[Resolve reachable definitions]
    Lib -->|Compiled templates| Link
    Link --> Emit[Relocate and emit]
```

`Load.imports` follows dependencies, and `Imports.create` checks that
the selected artifacts agree. A library rebuilt against one version of a
dependency cannot silently use a different fingerprint. Rebuild dependents
as well. The checksum covers the signature text, so even a documentation
change can affect an artifact's fingerprint.

The checksum detects accidental changes, not the origin of an artifact.
Use only trusted libraries and images. Rebuild libraries and their
dependents when the format changes, and use a matching PINE runtime.
Ordinary function bodies cross the boundary as graph templates, not
source terms. Verified equations for total functions are retained for
index checking. Each imported use gets fresh rank variables and layout
rows; the client solves the combined constraints without lowering the
imported bodies again.

## What a template contains

`Lower.template` packages the [polarized sharing graph](polarity.md) of a
definition with its dependencies, parameter and dispatch metadata,
and a count of local fan labels. References are still symbolic. The compiler
doesn't know which other templates a future executable will need.

## Closing the image

`Link.instances` starts at the entry template. It resolves reachable
references and may create [specialized instances](optimization.md). Emission
assigns concrete definition numbers and relocates fan labels so unrelated
template-local numbers don't accidentally coincide. Definition zero is the
entry point. The resulting image contains buffers, node slots, roots and
active pairs, with no runtime lookup of `.olib` files.

Relocation distinguishes sites in the static image. PINE still needs fresh
fan identities when expanding the same definition repeatedly. Confusing
those two moments would let independent recursive invocations interfere.