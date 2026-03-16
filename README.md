This implements some of the type system described in the paper ["1ML – Core and
Modules United"][1].

The implementation is mostly done by the AI, with user assistance for comparing
the implementation with the rules in the paper and testing.

This doesn't implement `wrap`/`unwrap`, and `rec` and `fix`, and doesn't
implement evaluation. Only the type checking (with inference) is implemented.

See `tests/` for example programs.

[1]: https://people.mpi-sws.org/~rossberg/1ml/
