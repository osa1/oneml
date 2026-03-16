build:
    cargo build

test: build
    goldentests target/debug/oneml tests '//'

update_test_expects: build
    #!/usr/bin/env bash
    shopt -s globstar

    goldentests target/debug/oneml tests '//' --overwrite

    # goldentests leaves two newlines at the end of the files, remove one of
    # them.
    for f in tests/**/*.1ml; do
        sed -i -e ':a' -e '/^\n*$/{$d;N;ba' -e '}' -e '$a\' "$f"
    done
