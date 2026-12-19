export class PdsError extends Error {
	constructor(detail: string) {
		super(detail);
		this.name = 'PdsError';
	}
}

export class ThrownError<T> extends PdsError {
	constructor(readonly error: string, detail: string, readonly data: T) {
		super(detail);
		this.name = error;
	}
}
